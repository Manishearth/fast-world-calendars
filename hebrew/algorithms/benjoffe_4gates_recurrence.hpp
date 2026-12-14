// MIT License

// Copyright (c) 2026 - Ben Joffe <https://www.benjoffe.com/>

// Permission is hereby granted, free of charge, to any person obtaining a copy
// of this software and associated documentation files (the "Software"), to deal
// in the Software without restriction, including without limitation the rights
// to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
// copies of the Software, and to permit persons to whom the Software is
// furnished to do so, subject to the following conditions:

// The above copyright notice and this permission notice shall be included in
// all copies or substantial portions of the Software.

// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
// IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
// FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
// AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
// LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
// OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
// SOFTWARE.

// Prototype derived from hebrew/algorithms/benjoffe.hpp, replacing the second
// year_to_rd call with a single-year algebraic Four Gates recurrence.

#ifndef HEBREW_BENJOFFE_4GATES_RECURRENCE_HPP
#define HEBREW_BENJOFFE_4GATES_RECURRENCE_HPP

#include <tuple>
#include <utility>

#include "hebrew/common.h"

struct hebrew_benjoffe_4gates_recurrence {

    // Month numbering scheme, used by the tests to normalise months.
    static constexpr HebrewMonths MONTHS = HebrewMonths::civil;

    /*****************/
    /**  Constants  **/
    /*****************/

    static constexpr int32_t EPOCH = -1373428;

    static constexpr uint32_t CPDAY = 24 * 1080; // 25920
    static constexpr uint32_t MFRAC = 12 * 1080 + 793; // 13753
    static constexpr uint32_t CHREM = (MFRAC << 16) / (CPDAY * 7) * 7; // 34769

    static constexpr uint64_t YEAR_NUM = 235ull * (29 * CPDAY + MFRAC);
    static constexpr uint64_t YEAR_DEN = 19ull * CPDAY;
    static constexpr uint32_t D_TO_YEAR = (YEAR_DEN << 40) / YEAR_NUM + 1;

    static constexpr uint32_t CYCLES = 47 * 9;
    static constexpr uint32_t CYCLES_M = 181440 * 19;
    static constexpr uint32_t CYCLES_D = 5358031;

    static constexpr int32_t SHIFT_M = 1887378 + CYCLES_M * CYCLES;
    static constexpr int32_t SHIFT_D = 2933804 + CYCLES_D * CYCLES;

    /*****************************/
    /**  Helper Math Functions  **/
    /*****************************/

    static inline uint32_t fast_mod_7(uint32_t d) {
        const uint32_t M = (1ull << 32) / 7 + 1; // 613,566,757
        return (d * M) >> 29;
    }

    static inline uint32_t fast_div_19(uint32_t x) {
        const uint32_t M = (1ull << 35) / 19 + 1; // 1,808,407,283
        return (uint64_t) x * M >> 35;
    }

    /********************************/
    /**  Helper Utility Functions  **/
    /********************************/

    static inline uint32_t calc_bump(uint32_t m_r, uint32_t d_r, uint32_t weekday) {
        const uint32_t mon_bump = (m_r <  7u && d_r >= 23269u);
        const uint32_t tue_bump = (m_r < 12u && d_r >= 16404u) * 2u;

        const uint32_t wkd_bump = 1u - (weekday & 1u);
        const uint32_t mol_bump = weekday ? tue_bump : mon_bump;
        return weekday > 1u ? wkd_bump : mol_bump;
    }

    // Days from EPOCH to the first day of `year`
    static inline int32_t year_to_rd(int32_t year) {
        const uint32_t m   = (uint32_t)year * 235u + (uint32_t)SHIFT_M;
        const uint32_t mon = fast_div_19(m);
        const uint32_t m_r = m - 19u * mon;

        const uint32_t mhi = mon / 65536u;
        const uint32_t d   = mon * MFRAC - mhi * (CHREM * CPDAY);
        const uint32_t d_d = d / CPDAY;
        const uint32_t d_r = d % CPDAY;

        const uint32_t weekday = fast_mod_7(mon + d_d);
        const uint32_t bump    = calc_bump(m_r, d_r, weekday);

        const uint32_t day = mon * 29u + mhi * CHREM + d_d;
        return (int32_t)(day - (uint32_t)SHIFT_D + bump);
    }

    // Single-call helper for to_rd: returns {start_rd_relative_to_epoch, is_leap, year_type (-1/0/+1)}
    // using the Four Gates molad recurrence for `year + 1`:
    //   - Regular year (m_r < 12, 12 lunations): +354 days (≡ +4 mod 7), +9516 halakim
    //   - Leap year   (m_r >= 12, 13 lunations): +383 days (≡ +5 mod 7), +23269 halakim
    static inline std::tuple<int32_t, bool, int32_t> year_to_rd_and_type(int32_t year) {
        const uint32_t m   = (uint32_t)year * 235u + (uint32_t)SHIFT_M;
        const uint32_t mon = fast_div_19(m);
        const uint32_t m_r = m - 19u * mon;

        const uint32_t mhi = mon / 65536u;
        const uint32_t d   = mon * MFRAC - mhi * (CHREM * CPDAY);
        const uint32_t d_d = d / CPDAY;
        const uint32_t d_r = d % CPDAY;

        const uint32_t weekday = fast_mod_7(mon + d_d);
        const uint32_t bump0   = calc_bump(m_r, d_r, weekday);

        const uint32_t leap     = m_r >= 12u;
        const uint32_t m_r1     = m_r + 7u - (leap ? 19u : 0u);
        const uint32_t d_r_sum  = d_r + (leap ? 23269u : 9516u);
        const uint32_t carry    = d_r_sum >= CPDAY;
        const uint32_t d_r1     = d_r_sum - (carry ? CPDAY : 0u);
        const uint32_t w1_raw   = weekday + 4u + leap + carry;
        const uint32_t weekday1 = w1_raw - (w1_raw >= 7u ? 7u : 0u);
        const uint32_t bump1    = calc_bump(m_r1, d_r1, weekday1);

        const uint32_t day    = mon * 29u + mhi * CHREM + d_d;
        const int32_t  start0 = (int32_t)(day - (uint32_t)SHIFT_D + bump0);
        const int32_t  type   = (int32_t)(carry + bump1) - (int32_t)(bump0 + leap);
        return { start0, leap != 0u, type };
    }

    static inline std::pair<int32_t, uint32_t> year_to_rd_and_len(int32_t year) {
        auto [start0, leap, type] = year_to_rd_and_type(year);
        const uint32_t len = (uint32_t)((leap ? 384 : 354) + type);
        return { start0, len };
    }

    static inline auto rd_to_year_len_doy(int32_t rd) {
        static constexpr int32_t SHIFT = ((347ll - EPOCH) * D_TO_YEAR) >> 32;
        const int32_t offset   = (int64_t)rd * D_TO_YEAR >> 32;
        const int32_t est_year = (offset + SHIFT) >> 8;

        auto [start0, len] = year_to_rd_and_len(est_year);
        const uint32_t doy0 = (uint32_t)rd - (uint32_t)EPOCH - (uint32_t)start0;

        // `est_year` never overshoots and undershoots by at most 39 days.
        // Whenever it undershoots, `doy = doy0 - len < 59`, where all Hebrew
        // years share identical month lengths (59-day identical-prefix invariant).
        const bool     undershot = doy0 >= len;
        const int32_t  year      = est_year + undershot;
        const uint32_t doy       = undershot ? (doy0 - len) : doy0;

        return std::tuple<int32_t, uint32_t, uint32_t>{ year, len, doy };
    }

    static inline auto get_month_day(uint32_t doy, uint32_t len) {
        const uint32_t k = doy < 88 ? 239 : 187;
        const uint32_t p = (len * k) % 256;
        const uint32_t n = doy * 2218 + 62048 + p * 32;
        const uint32_t mon = (n / 65536);
        const uint32_t day = (n % 65536) / 2218 + 1;
        return std::pair<uint32_t, uint32_t>{ mon, day };
    }

    /*****************************/
    /**  Main Public Functions  **/
    /*****************************/

    static inline hebrew_date_t from_rd(int32_t rd) {
        auto [year, len, doy] = rd_to_year_len_doy(rd);
        auto [mon, day] = get_month_day(doy, len);
        return hebrew_date_t{ year, mon, day };
    }

    // Hebrew year to year-length [353, 354, 355, 383, 384, 385], skipping `day` construction.
    static inline uint32_t year_size(int32_t year) {
        const uint32_t m   = (uint32_t)year * 235u + (uint32_t)SHIFT_M;
        const uint32_t mon = fast_div_19(m);
        const uint32_t m_r = m - 19u * mon;

        const uint32_t mhi = mon / 65536u;
        const uint32_t d   = mon * MFRAC - mhi * (CHREM * CPDAY);
        const uint32_t d_d = d / CPDAY;
        const uint32_t d_r = d % CPDAY;

        const uint32_t weekday = fast_mod_7(mon + d_d);
        const uint32_t bump0   = calc_bump(m_r, d_r, weekday);

        const uint32_t leap     = m_r >= 12u;
        const uint32_t m_r1     = m_r + 7u - (leap ? 19u : 0u);
        const uint32_t d_r_sum  = d_r + (leap ? 23269u : 9516u);
        const uint32_t carry    = d_r_sum >= CPDAY;
        const uint32_t d_r1     = d_r_sum - (carry ? CPDAY : 0u);
        const uint32_t w1_raw   = weekday + 4u + leap + carry;
        const uint32_t weekday1 = w1_raw - (w1_raw >= 7u ? 7u : 0u);
        const uint32_t bump1    = calc_bump(m_r1, d_r1, weekday1);

        return 354u + (leap ? 29u : 0u) + carry + bump1 - bump0;
    }

    static inline uint32_t month_size(uint32_t month, uint32_t len) {
        const bool leap_adj = month >= 6 && len > 355;
        const bool type_adj = month == (len * 0x44280000u >> 30);
        return 29 + ((month & 1) ^ (leap_adj || type_adj));
    }

    static inline bool is_leap(int32_t year) {
        constexpr uint32_t MUL = (7ull << 32) / 19;
        constexpr uint32_t A = 0x14360000;
        return (uint32_t) year * MUL + A < MUL;
    }

    static inline int32_t to_rd(int32_t year, uint32_t month, uint32_t day) {
        auto [y, leap, type] = year_to_rd_and_type(year);

        const uint32_t m = (month * 945 + leap * 8 - 926) / 32;
        const int32_t  d = (int32_t)(5 - month * 2) < type ? day + type : day;

        return (EPOCH - 1) + y + m + d;
    }

    /*************************/
    /**  Date Manipulation  **/
    /*************************/

    static inline hebrew_date_t clamp_day(hebrew_date_t ymd) {
        const uint32_t max_day = month_size(ymd.month, year_size(ymd.year));
        const uint32_t day = ymd.day > max_day ? max_day : ymd.day;
        return hebrew_date_t{ymd.year, ymd.month, day};
    }

    static inline hebrew_date_t add_years(hebrew_date_t ymd, int32_t delta) {
        const int32_t new_year = ymd.year + delta;
        const bool old_leap = is_leap(ymd.year);
        const bool new_leap = is_leap(new_year);
        const uint32_t new_month = ymd.month + (ymd.month >= 6u + old_leap ?
                                                new_leap - old_leap : 0);
        return clamp_day(hebrew_date_t{new_year, new_month, ymd.day});
    }

    static inline int32_t floordiv_19(int32_t x) {
        const int32_t M = ((1ll << 35) / 19 + 1);
        const int32_t m = M + (x >> 31);
        return (int64_t) x * m >> 35;
    }

    static inline int32_t floordiv_235(int32_t x) {
        const int32_t M = ((1ll << 38) / 235);
        const int32_t t = x + (uint32_t(x) < 0x7FFFFFFF);
        return (int64_t) t * M >> 38;
    }

    static inline uint32_t floormod_235(int32_t x) {
        return x - floordiv_235(x) * 235;
    }

    static inline hebrew_date_t add_months(hebrew_date_t ymd, int32_t delta) {
        const int32_t  n = floordiv_19(235 * ymd.year + 469);
        const int32_t  t = (n + ymd.month + delta) * 19;
        const int32_t  q = floordiv_235(t);
        const uint32_t r = floormod_235(t);

        const int32_t  new_year = q - 2;
        const uint32_t new_month = r / 19 + 1;

        return clamp_day(hebrew_date_t{new_year, new_month, ymd.day});
    }

    static inline hebrew_date_t add_days(hebrew_date_t ymd, int32_t delta) {
        const int32_t rd = to_rd(ymd.year, ymd.month, ymd.day);
        return from_rd(rd + delta);
    }

}; // struct hebrew_benjoffe_4gates_recurrence

#endif // HEBREW_BENJOFFE_4GATES_RECURRENCE_HPP

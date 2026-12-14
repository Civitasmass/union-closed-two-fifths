/-
Copyright (c) 2026 Jing Qian. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import C6V4.CertGroup0
public import C6V4.CertGroup1
public import C6V4.CertGroup2
public import C6V4.CertGroup3
public import C6V4.CertGroup4
public import C6V4.CertGroup5
public import C6V4.CertGroup6
public import C6V4.CertGroup7
public import C6V4.CertGroup8
public import C6V4.CertGroup9
public import C6V4.CertGroup10
public import C6V4.CertGroup11

/-! Pure-kernel cover theorem stitching all 12 certificate groups across the 64 bands. -/

@[expose] public section

namespace C6V4

theorem all_bands_v4_sound {n : ℕ} (μ : FinDist (Word n)) (i : Fin n)
    (hm : s_v4 ≤ (μ.map (fun w => w i)).p false)
    (hlo : (100 : ℝ) / (TICKS_V4 : ℝ) ≤ e_site μ i)
    (hhi : e_site μ i ≤ (674000000000 : ℝ) / (TICKS_V4 : ℝ)) :
    delta_v4 * e_site μ i ≤ S_site_v4 μ i := by
  by_cases hg0 : e_site μ i ≤ (300 : ℝ) / (TICKS_V4 : ℝ)
  · exact group0_sound μ i hm hlo hg0
  · have hlo : (300 : ℝ) / (TICKS_V4 : ℝ) ≤ e_site μ i := le_of_not_ge hg0
    by_cases hg1 : e_site μ i ≤ (1000 : ℝ) / (TICKS_V4 : ℝ)
    · exact group1_sound μ i hm hlo hg1
    · have hlo : (1000 : ℝ) / (TICKS_V4 : ℝ) ≤ e_site μ i := le_of_not_ge hg1
      by_cases hg2 : e_site μ i ≤ (10000 : ℝ) / (TICKS_V4 : ℝ)
      · exact group2_sound μ i hm hlo hg2
      · have hlo : (10000 : ℝ) / (TICKS_V4 : ℝ) ≤ e_site μ i := le_of_not_ge hg2
        by_cases hg3 : e_site μ i ≤ (100000 : ℝ) / (TICKS_V4 : ℝ)
        · exact group3_sound μ i hm hlo hg3
        · have hlo : (100000 : ℝ) / (TICKS_V4 : ℝ) ≤ e_site μ i := le_of_not_ge hg3
          by_cases hg4 : e_site μ i ≤ (3000000 : ℝ) / (TICKS_V4 : ℝ)
          · exact group4_sound μ i hm hlo hg4
          · have hlo : (3000000 : ℝ) / (TICKS_V4 : ℝ) ≤ e_site μ i := le_of_not_ge hg4
            by_cases hg5 : e_site μ i ≤ (800000000 : ℝ) / (TICKS_V4 : ℝ)
            · exact group5_sound μ i hm hlo hg5
            · have hlo : (800000000 : ℝ) / (TICKS_V4 : ℝ) ≤ e_site μ i := le_of_not_ge hg5
              by_cases hg6 : e_site μ i ≤ (407000000000 : ℝ) / (TICKS_V4 : ℝ)
              · exact group6_sound μ i hm hlo hg6
              · have hlo : (407000000000 : ℝ) / (TICKS_V4 : ℝ) ≤ e_site μ i := le_of_not_ge hg6
                by_cases hg7 : e_site μ i ≤ (500000000000 : ℝ) / (TICKS_V4 : ℝ)
                · exact group7_sound μ i hm hlo hg7
                · have hlo : (500000000000 : ℝ) / (TICKS_V4 : ℝ) ≤ e_site μ i := le_of_not_ge hg7
                  by_cases hg8 : e_site μ i ≤ (640000000000 : ℝ) / (TICKS_V4 : ℝ)
                  · exact group8_sound μ i hm hlo hg8
                  · have hlo : (640000000000 : ℝ) / (TICKS_V4 : ℝ) ≤ e_site μ i := le_of_not_ge hg8
                    by_cases hg9 : e_site μ i ≤ (665000000000 : ℝ) / (TICKS_V4 : ℝ)
                    · exact group9_sound μ i hm hlo hg9
                    · have hlo : (665000000000 : ℝ) / (TICKS_V4 : ℝ) ≤ e_site μ i := le_of_not_ge hg9
                      by_cases hg10 : e_site μ i ≤ (672000000000 : ℝ) / (TICKS_V4 : ℝ)
                      · exact group10_sound μ i hm hlo hg10
                      · have hlo : (672000000000 : ℝ) / (TICKS_V4 : ℝ) ≤ e_site μ i := le_of_not_ge hg10
                        exact group11_sound μ i hm hlo hhi

end C6V4

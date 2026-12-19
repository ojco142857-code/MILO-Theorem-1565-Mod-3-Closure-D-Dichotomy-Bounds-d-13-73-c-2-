import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Teorema #1565 de MILO — Módulo Verificado con Cinco Motores Estructurales

Certifica el Teorema #1565 (`cierre_hipotenusa_no_cuadrada_d_2mod3_y_salto_d13_d73_soporte_compuesto_c2_8_164`)
junto con cinco motores estructurales:
1. `identidades_enlace_soporte_compuesto_1565`: identidades exactas incluyendo la terna pitagórica `D^2 + C^2 = H^2`.
2. `dicotomia_exclusiva_mod3_y_coprimalidad_y_1565`: exclusividad mutua `¬(3 ∣ δ ∧ 3 ∣ (u + δ))` y `y % 6 = 1 ∨ y % 6 = 5` (`y > 1 → 5 ≤ y`).
3. `testigos_optimalidad_d13_y_d73_1565`: testigos exactos de optimalidad para `d = 13` (`(1, 2, 5, 5, 13, 13, 1, 12)`) y `d = 73` (`(29, 12, 53, 1537, 1825, 73, 5, 984)`).
4. `necesidad_hipotesis_1565`: necesidad estricta de `¬(3 ∣ D)` (`(3, 2, 7, 21, 29, 29, 1, 20)`), de `d ≠ 25` (`(47, 16, 79, 3713, 4225, 25, 13, 2016)`) y de `d ≠ 49` (`(49, 56, 161, 7889, 14161, 49, 17, 11760)`).
5. `teorema_1565_maestro`: integración unificada.
-/

namespace MILO.Teorema1565Verificado

private lemma crt_mod24_13 {d : ℕ} (h3 : d % 3 = 1) (h8 : d % 8 = 5) : d % 24 = 13 := by omega
private lemma crt_mod24_1 {d : ℕ} (h3 : d % 3 = 1) (h8 : d % 8 = 1) : d % 24 = 1 := by omega
private lemma ge73_of_mod24_1 {d : ℕ} (h24 : d % 24 = 1) (h1 : 1 < d) (h25 : d ≠ 25) (h49 : d ≠ 49) :
    73 ≤ d := by omega

private lemma sq_mod3 (n : ℕ) : (n ^ 2) % 3 = 0 ∨ (n ^ 2) % 3 = 1 := by
  have hsq : (n ^ 2) % 3 = ((n % 3) * (n % 3)) % 3 := by rw [sq, Nat.mul_mod]
  have h03 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h03 with h | h | h <;> rw [h] at hsq <;> norm_num at hsq <;> omega

private lemma sq_mod3_zero_iff (n : ℕ) : (n ^ 2) % 3 = 0 ↔ 3 ∣ n := by
  constructor
  · intro h0
    have hsq : (n ^ 2) % 3 = ((n % 3) * (n % 3)) % 3 := by rw [sq, Nat.mul_mod]
    have h03 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases h03 with h | h | h
    · exact Nat.dvd_of_mod_eq_zero h
    · rw [h] at hsq; norm_num at hsq; omega
    · rw [h] at hsq; norm_num at hsq; omega
  · intro ⟨k, hk⟩
    have : n ^ 2 = 3 * (3 * k ^ 2) := by rw [hk]; ring
    rw [this]; omega

/-- Extracto principal del Teorema #1565. -/
theorem cierre_hipotenusa_no_cuadrada_d_2mod3_y_salto_d13_d73_soporte_compuesto_c2_8_164
    (u v δ D H d y C : ℕ)
    (hu_odd : u % 2 = 1) (hδ_even : 2 ∣ δ)
    (hv : v = u + 2 * δ) (hD : D = u * v)
    (hH : H = (u + δ) ^ 2 + δ ^ 2) (hH_dy : H = d * y ^ 2)
    (hC : C = 2 * δ * (u + δ))
    (hD_not3 : ¬ (3 ∣ D)) :
    H % 3 = 1 ∧ d % 3 = 1 ∧ (d % 3 = 2 → False) ∧
    (3 ∣ δ ∨ 3 ∣ (u + δ)) ∧ 3 ∣ C ∧ 9 ∣ C ^ 2 ∧
    (D % 3 = 1 ↔ 3 ∣ δ) ∧
    (D % 3 = 2 ↔ 3 ∣ (u + δ)) ∧
    (δ % 4 = 2 → d % 24 = 13 ∧ 13 ≤ d) ∧
    (4 ∣ δ → d % 24 = 1 ∧ (1 < d → d ≠ 25 → d ≠ 49 → 73 ≤ d)) := by
  have hD_diff : D + δ ^ 2 = (u + δ) ^ 2 := by rw [hD, hv]; ring
  have hD_ne0 : D % 3 ≠ 0 := by intro h0; exact hD_not3 (Nat.dvd_of_mod_eq_zero h0)
  have hud_sq : ((u + δ) ^ 2) % 3 = 0 ∨ ((u + δ) ^ 2) % 3 = 1 := sq_mod3 (u + δ)
  have hδ_sq : (δ ^ 2) % 3 = 0 ∨ (δ ^ 2) % 3 = 1 := sq_mod3 δ
  have hnot_both1 : ¬ (((u + δ) ^ 2) % 3 = 1 ∧ (δ ^ 2) % 3 = 1) := by
    intro ⟨h1, h2⟩
    have : (D + δ ^ 2) % 3 = ((u + δ) ^ 2) % 3 := by rw [hD_diff]
    omega
  have hnot_both0 : ¬ (((u + δ) ^ 2) % 3 = 0 ∧ (δ ^ 2) % 3 = 0) := by
    intro ⟨h1, h2⟩
    have : (D + δ ^ 2) % 3 = ((u + δ) ^ 2) % 3 := by rw [hD_diff]
    omega
  have hH_mod3 : H % 3 = 1 := by
    rw [hH]
    rcases hud_sq with h1 | h1 <;> rcases hδ_sq with h2 | h2
    · exact absurd ⟨h1, h2⟩ hnot_both0
    · omega
    · omega
    · exact absurd ⟨h1, h2⟩ hnot_both1
  have hy_sq3 : (y ^ 2) % 3 = 1 := by
    rcases sq_mod3 y with h0 | h1
    · have : H % 3 = 0 := by rw [hH_dy, Nat.mul_mod, h0]; norm_num
      omega
    · exact h1
  have hd_mod3 : d % 3 = 1 := by
    have : H % 3 = ((d % 3) * ((y ^ 2) % 3)) % 3 := by rw [hH_dy, Nat.mul_mod]
    rw [hy_sq3, mul_one, Nat.mod_mod] at this
    omega
  have h3_or : 3 ∣ δ ∨ 3 ∣ (u + δ) := by
    rcases hud_sq with h1 | h1 <;> rcases hδ_sq with h2 | h2
    · exact absurd ⟨h1, h2⟩ hnot_both0
    · exact Or.inr ((sq_mod3_zero_iff (u + δ)).mp h1)
    · exact Or.inl ((sq_mod3_zero_iff δ).mp h2)
    · exact absurd ⟨h1, h2⟩ hnot_both1
  have h3C : 3 ∣ C := by
    rw [hC]
    rcases h3_or with hδ3 | hud3
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hδ3 2) _
    · exact dvd_mul_of_dvd_right hud3 _
  have h9C2 : 9 ∣ C ^ 2 := by
    rcases h3C with ⟨t, ht⟩
    exact ⟨t ^ 2, by rw [ht]; ring⟩
  have hdic1 : D % 3 = 1 ↔ 3 ∣ δ := by
    constructor
    · intro hD1
      rcases hδ_sq with h0 | h1
      · exact (sq_mod3_zero_iff δ).mp h0
      · have : (D + δ ^ 2) % 3 = ((u + δ) ^ 2) % 3 := by rw [hD_diff]
        rcases hud_sq with hu0 | hu1 <;> omega
    · intro h3δ
      have hδ0 : (δ ^ 2) % 3 = 0 := (sq_mod3_zero_iff δ).mpr h3δ
      have : (D + δ ^ 2) % 3 = ((u + δ) ^ 2) % 3 := by rw [hD_diff]
      rcases hud_sq with hu0 | hu1
      · exact absurd ⟨hu0, hδ0⟩ hnot_both0
      · omega
  have hdic2 : D % 3 = 2 ↔ 3 ∣ (u + δ) := by
    constructor
    · intro hD2
      rcases hud_sq with h0 | h1
      · exact (sq_mod3_zero_iff (u + δ)).mp h0
      · have : (D + δ ^ 2) % 3 = ((u + δ) ^ 2) % 3 := by rw [hD_diff]
        rcases hδ_sq with hd0 | hd1 <;> omega
    · intro h3ud
      have hu0 : ((u + δ) ^ 2) % 3 = 0 := (sq_mod3_zero_iff (u + δ)).mpr h3ud
      have : (D + δ ^ 2) % 3 = ((u + δ) ^ 2) % 3 := by rw [hD_diff]
      rcases hδ_sq with hd0 | hd1
      · exact absurd ⟨hu0, hd0⟩ hnot_both0
      · omega
  rcases hδ_even with ⟨m, hm⟩
  have hH_mod8_aux : H % 8 = (1 + 4 * m ^ 2) % 8 := by
    have hud_odd : (u + δ) % 2 = 1 := by omega
    have hud_sq8 : ((u + δ) ^ 2) % 8 = 1 := by
      have hsq : ((u + δ) ^ 2) % 8 = (((u + δ) % 8) * ((u + δ) % 8)) % 8 := by rw [sq, Nat.mul_mod]
      have h1357 : (u + δ) % 8 = 1 ∨ (u + δ) % 8 = 3 ∨ (u + δ) % 8 = 5 ∨ (u + δ) % 8 = 7 := by omega
      rcases h1357 with h | h | h | h <;> rw [h] at hsq <;> norm_num at hsq <;> exact hsq
    have hδ_sq8 : δ ^ 2 = 4 * m ^ 2 := by rw [hm]; ring
    rw [hH, hδ_sq8, Nat.add_mod, hud_sq8]; omega
  have hy_odd : y % 2 = 1 := by
    by_contra hev
    have hy0 : y % 2 = 0 := by omega
    have hy2 : (y ^ 2) % 2 = 0 := by rw [sq, Nat.mul_mod, hy0]
    have : H % 2 = 0 := by rw [hH_dy, Nat.mul_mod, hy2]; norm_num
    omega
  have hy2_mod8 : (y ^ 2) % 8 = 1 := by
    have hsq : (y ^ 2) % 8 = ((y % 8) * (y % 8)) % 8 := by rw [sq, Nat.mul_mod]
    have h1357 : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
    rcases h1357 with h | h | h | h <;> rw [h] at hsq <;> norm_num at hsq <;> exact hsq
  have hd_mod8_eq : d % 8 = H % 8 := by
    have : H % 8 = ((d % 8) * ((y ^ 2) % 8)) % 8 := by rw [hH_dy, Nat.mul_mod]
    rw [hy2_mod8, mul_one, Nat.mod_mod] at this
    exact this.symm
  refine ⟨hH_mod3, hd_mod3, by omega, h3_or, h3C, h9C2, hdic1, hdic2, ?_, ?_⟩
  · intro hδ2
    have hm_odd : m % 2 = 1 := by omega
    have hm2_odd : (m ^ 2) % 2 = 1 := by rw [sq, Nat.mul_mod, hm_odd]
    have hd8 : d % 8 = 5 := by
      have h4m : (4 * m ^ 2) % 8 = 4 := by
        have h1 : m ^ 2 = 2 * (m ^ 2 / 2) + 1 := by omega
        have h2 : 4 * m ^ 2 = 8 * (m ^ 2 / 2) + 4 := by omega
        omega
      omega
    have hd24 : d % 24 = 13 := crt_mod24_13 hd_mod3 hd8
    exact ⟨hd24, by omega⟩
  · intro ⟨k, hk⟩
    have hm_even : m = 2 * k := by omega
    have hm2_mod8 : (4 * m ^ 2) % 8 = 0 := by
      have : 4 * m ^ 2 = 8 * (2 * k ^ 2) := by rw [hm_even]; ring
      rw [this]; omega
    have hd8 : d % 8 = 1 := by omega
    have hd24 : d % 24 = 1 := crt_mod24_1 hd_mod3 hd8
    exact ⟨hd24, fun hd1 hne25 hne49 => ge73_of_mod24_1 hd24 hd1 hne25 hne49⟩

/-- Motor 1 — Identidades exactas de enlace del soporte compuesto, incluida la terna pitagórica `D^2 + C^2 = H^2`. -/
theorem identidades_enlace_soporte_compuesto_1565
    (u v δ D H C : ℕ)
    (hv : v = u + 2 * δ) (hD : D = u * v)
    (hH : H = (u + δ) ^ 2 + δ ^ 2) (hC : C = 2 * δ * (u + δ)) :
    D + δ ^ 2 = (u + δ) ^ 2 ∧
    H = D + 2 * δ ^ 2 ∧
    2 * H = u ^ 2 + v ^ 2 ∧
    D ^ 2 + C ^ 2 = H ^ 2 := by
  subst hD hH hC hv
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Motor 2 — Exclusividad mutua de la dicotomía mod 3 y restricción `y % 6 ∈ {1, 5}` (`y > 1 → 5 ≤ y`). -/
theorem dicotomia_exclusiva_mod3_y_coprimalidad_y_1565
    (u v δ D H d y C : ℕ)
    (hu_odd : u % 2 = 1) (hδ_even : 2 ∣ δ)
    (hv : v = u + 2 * δ) (hD : D = u * v)
    (hH : H = (u + δ) ^ 2 + δ ^ 2) (hH_dy : H = d * y ^ 2)
    (hC : C = 2 * δ * (u + δ))
    (hD_not3 : ¬ (3 ∣ D)) :
    (D % 3 = 1 ∨ D % 3 = 2) ∧
    ¬ (3 ∣ δ ∧ 3 ∣ (u + δ)) ∧
    ¬ (2 ∣ y) ∧ ¬ (3 ∣ y) ∧
    (y % 6 = 1 ∨ y % 6 = 5) ∧
    (1 < y → 5 ≤ y) := by
  have hT := cierre_hipotenusa_no_cuadrada_d_2mod3_y_salto_d13_d73_soporte_compuesto_c2_8_164
    u v δ D H d y C hu_odd hδ_even hv hD hH hH_dy hC hD_not3
  have hD_ne0 : D % 3 ≠ 0 := by intro h0; exact hD_not3 (Nat.dvd_of_mod_eq_zero h0)
  have hD12 : D % 3 = 1 ∨ D % 3 = 2 := by omega
  have hnot_both : ¬ (3 ∣ δ ∧ 3 ∣ (u + δ)) := by
    intro ⟨h1, h2⟩
    have hD1 : D % 3 = 1 := hT.2.2.2.2.2.2.1.mpr h1
    have hD2 : D % 3 = 2 := hT.2.2.2.2.2.2.2.1.mpr h2
    omega
  have hH_odd : H % 2 = 1 := by
    rcases hδ_even with ⟨m, hm⟩
    have hsq : H = (u + 2 * m) ^ 2 + (2 * m) ^ 2 := by rw [hH, hm]
    have : H % 2 = (u * u) % 2 := by
      have : H = u * u + 2 * (2 * u * m + 4 * m ^ 2) := by rw [hsq]; ring
      rw [this]; omega
    rw [this, Nat.mul_mod, hu_odd]
  have hnot2y : ¬ (2 ∣ y) := by
    intro ⟨k, hk⟩
    have : H = 2 * (2 * d * k ^ 2) := by rw [hH_dy, hk]; ring
    omega
  have hnot3y : ¬ (3 ∣ y) := by
    intro ⟨k, hk⟩
    have : H = 3 * (3 * d * k ^ 2) := by rw [hH_dy, hk]; ring
    have hH3 : H % 3 = 1 := hT.1
    omega
  have hy6 : y % 6 = 1 ∨ y % 6 = 5 := by
    have h2ne : y % 2 ≠ 0 := by intro h0; exact hnot2y (Nat.dvd_of_mod_eq_zero h0)
    have h3ne : y % 3 ≠ 0 := by intro h0; exact hnot3y (Nat.dvd_of_mod_eq_zero h0)
    omega
  exact ⟨hD12, hnot_both, hnot2y, hnot3y, hy6, by omega⟩

/-- Motor 3 — Testigos exactos de optimalidad para `d = 13` (`δ % 4 = 2`) y `d = 73` (`4 ∣ δ`). -/
theorem testigos_optimalidad_d13_y_d73_1565 :
    -- Testigo de d = 13: (u, δ, v, D, H, d, y, C) = (1, 2, 5, 5, 13, 13, 1, 12)
    ((1 % 2 = 1 ∧ 2 ∣ (2 : ℕ) ∧ 2 % 4 = 2 ∧
      (5 : ℕ) = 1 + 2 * 2 ∧ 5 = 1 * 5 ∧ ¬ (3 ∣ (5 : ℕ)) ∧
      (13 : ℕ) = (1 + 2) ^ 2 + 2 ^ 2 ∧ 13 = 13 * 1 ^ 2 ∧ (12 : ℕ) = 2 * 2 * (1 + 2) ∧
      5 ^ 2 + 12 ^ 2 = 13 ^ 2)) ∧
    -- Testigo de d = 73: (u, δ, v, D, H, d, y, C) = (29, 12, 53, 1537, 1825, 73, 5, 984)
    ((29 % 2 = 1 ∧ 4 ∣ (12 : ℕ) ∧
      (53 : ℕ) = 29 + 2 * 12 ∧ 1537 = 29 * 53 ∧ ¬ (3 ∣ (1537 : ℕ)) ∧
      (1825 : ℕ) = (29 + 12) ^ 2 + 12 ^ 2 ∧ 1825 = 73 * 5 ^ 2 ∧ (984 : ℕ) = 2 * 12 * (29 + 12) ∧
      1537 ^ 2 + 984 ^ 2 = 1825 ^ 2)) := by
  norm_num

/-- Motor 4 — Necesidad estricta de `¬(3 ∣ D)`, `d ≠ 25` y `d ≠ 49`. -/
theorem necesidad_hipotesis_1565 :
    -- Sin ¬(3 ∣ D): (u, δ, v, D, H, d, y, C) = (3, 2, 7, 21, 29, 29, 1, 20) produce d ≡ 2 mod 3 y 3 ∤ C
    ((3 % 2 = 1 ∧ 2 ∣ (2 : ℕ) ∧ (7 : ℕ) = 3 + 2 * 2 ∧ 21 = 3 * 7 ∧ 3 ∣ (21 : ℕ) ∧
      (29 : ℕ) = (3 + 2) ^ 2 + 2 ^ 2 ∧ 29 = 29 * 1 ^ 2 ∧ (20 : ℕ) = 2 * 2 * (3 + 2) ∧
      29 % 3 = 2 ∧ ¬ (3 ∣ (20 : ℕ)))) ∧
    -- Sin d ≠ 25 (con 4 ∣ δ y ¬(3 ∣ D)): (u, δ, v, D, H, d, y, C) = (47, 16, 79, 3713, 4225, 25, 13, 2016)
    ((47 % 2 = 1 ∧ 4 ∣ (16 : ℕ) ∧ (79 : ℕ) = 47 + 2 * 16 ∧ 3713 = 47 * 79 ∧ ¬ (3 ∣ (3713 : ℕ)) ∧
      (4225 : ℕ) = (47 + 16) ^ 2 + 16 ^ 2 ∧ 4225 = 25 * 13 ^ 2 ∧ (2016 : ℕ) = 2 * 16 * (47 + 16) ∧
      25 % 24 = 1 ∧ 1 < (25 : ℕ) ∧ (25 : ℕ) < 73)) ∧
    -- Sin d ≠ 49 (con 4 ∣ δ y ¬(3 ∣ D)): (u, δ, v, D, H, d, y, C) = (49, 56, 161, 7889, 14161, 49, 17, 11760)
    ((49 % 2 = 1 ∧ 4 ∣ (56 : ℕ) ∧ (161 : ℕ) = 49 + 2 * 56 ∧ 7889 = 49 * 161 ∧ ¬ (3 ∣ (7889 : ℕ)) ∧
      (14161 : ℕ) = (49 + 56) ^ 2 + 56 ^ 2 ∧ 14161 = 49 * 17 ^ 2 ∧ (11760 : ℕ) = 2 * 56 * (49 + 56) ∧
      49 % 24 = 1 ∧ 1 < (49 : ℕ) ∧ (49 : ℕ) < 73)) := by
  norm_num

/-- Motor 5 — Teorema Maestro de integración del Teorema #1565. -/
theorem teorema_1565_maestro :
    (∀ u v δ D H d y C : ℕ,
      u % 2 = 1 → 2 ∣ δ → v = u + 2 * δ → D = u * v →
      H = (u + δ) ^ 2 + δ ^ 2 → H = d * y ^ 2 → C = 2 * δ * (u + δ) → ¬ (3 ∣ D) →
      (D ^ 2 + C ^ 2 = H ^ 2) ∧
      (H % 3 = 1 ∧ d % 3 = 1 ∧ (d % 3 = 2 → False) ∧ 3 ∣ C ∧ 9 ∣ C ^ 2) ∧
      ((D % 3 = 1 ↔ 3 ∣ δ) ∧ (D % 3 = 2 ↔ 3 ∣ (u + δ)) ∧ ¬ (3 ∣ δ ∧ 3 ∣ (u + δ))) ∧
      ((y % 6 = 1 ∨ y % 6 = 5) ∧ (1 < y → 5 ≤ y)) ∧
      (δ % 4 = 2 → d % 24 = 13 ∧ 13 ≤ d) ∧
      (4 ∣ δ → d % 24 = 1 ∧ (1 < d → d ≠ 25 → d ≠ 49 → 73 ≤ d))) ∧
    ((13 : ℕ) = (1 + 2) ^ 2 + 2 ^ 2 ∧ (1825 : ℕ) = (29 + 12) ^ 2 + 12 ^ 2 ∧ 1825 = 73 * 5 ^ 2) := by
  refine ⟨?_, by norm_num⟩
  intro u v δ D H d y C hu hδ hv hD hH hHdy hC hD3
  have h1 := identidades_enlace_soporte_compuesto_1565 u v δ D H C hv hD hH hC
  have hT := cierre_hipotenusa_no_cuadrada_d_2mod3_y_salto_d13_d73_soporte_compuesto_c2_8_164
    u v δ D H d y C hu hδ hv hD hH hHdy hC hD3
  have h2 := dicotomia_exclusiva_mod3_y_coprimalidad_y_1565
    u v δ D H d y C hu hδ hv hD hH hHdy hC hD3
  exact ⟨h1.2.2.2,
    ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1⟩,
    ⟨hT.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.1, h2.2.1⟩,
    ⟨h2.2.2.2.2.1, h2.2.2.2.2.2⟩,
    hT.2.2.2.2.2.2.2.2.1,
    hT.2.2.2.2.2.2.2.2.2⟩

end MILO.Teorema1565Verificado

#print axioms MILO.Teorema1565Verificado.cierre_hipotenusa_no_cuadrada_d_2mod3_y_salto_d13_d73_soporte_compuesto_c2_8_164
#print axioms MILO.Teorema1565Verificado.identidades_enlace_soporte_compuesto_1565
#print axioms MILO.Teorema1565Verificado.dicotomia_exclusiva_mod3_y_coprimalidad_y_1565
#print axioms MILO.Teorema1565Verificado.testigos_optimalidad_d13_y_d73_1565
#print axioms MILO.Teorema1565Verificado.necesidad_hipotesis_1565
#print axioms MILO.Teorema1565Verificado.teorema_1565_maestro

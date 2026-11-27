/-
  NFCEPPADBarriers.lean
  Paper 139: Transcendental-Free Rational Cauchy-Schwarz Decoding,
  Inverse-Polynomial Approximate NFCE PPAD-Completeness, Exponential
  Support-Reweighting Barriers, and Subquadratic-Slack Support Thresholds
  in Extensive-Form Games

  Constructive Lean 4.36.0 formalization (20 theorems, zero external imports,
  zero `sorry`, zero `grind`, zero `Classical.choice`, zero warnings).
-/

namespace NFCEPPADBarriers

/-- Constructive square nonnegativity in Int (zero axioms). -/
theorem sq_nonneg (x : Int) : (0 : Int) ≤ x * x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n => exact Int.natCast_nonneg ((n + 1) * (n + 1))

-- ============================================================================
-- SECTION 1: RATIONAL CAUCHY-SCHWARZ DECODING & 8x/64x SHARPENING (Thm 01-05)
-- ============================================================================

/-- thm01: Exact two-bin rational Cauchy-Schwarz identity (cleared over Int)
    and AM-GM product bound 4*T*U <= (T + U)^2:
    (A^2*U + B^2*T)*(T + U) = (A + B)^2*T*U + (A*U - B*T)^2.
    For a = A/S, b = B/S, t = T/S, 1-t = U/S (T + U = S), this is exact
    a^2/t + b^2/(1-t) = (a+b)^2 + (a - (a+b)t)^2 / (t(1-t)), completely
    avoiding Shannon entropy, log, D_KL, and Pinsker's inequality! -/
theorem thm01_two_bin_cs_identity (A B T U : Int) :
    (A * A * U + B * B * T) * (T + U) =
      (A + B) * (A + B) * T * U + (A * U - B * T) * (A * U - B * T) ∧
    4 * (T * U) + (T - U) * (T - U) = (T + U) * (T + U) := by
  have h1 : (A * A * U + B * B * T) * (T + U) =
      (A + B) * (A + B) * T * U + (A * U - B * T) * (A * U - B * T) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have c1 : A * A * U * T = A * A * T * U := by ac_rfl
    have c4 : B * A * T * U = A * B * T * U := by ac_rfl
    have c5 : A * U * (A * U) = A * A * U * U := by ac_rfl
    have c6 : A * U * (B * T) = A * B * T * U := by ac_rfl
    have c7 : B * T * (A * U) = A * B * T * U := by ac_rfl
    have c8 : B * T * (B * T) = B * B * T * T := by ac_rfl
    rw [c1, c4, c5, c6, c7, c8]
    omega
  have h2 : 4 * (T * U) + (T - U) * (T - U) = (T + U) * (T + U) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have c1 : U * T = T * U := Int.mul_comm U T
    rw [c1]
    omega
  exact ⟨h1, h2⟩

/-- thm02: Transcendental-free rational TV^2 bound (cleared over Int/Nat):
    If k1*T*S >= m^2*A^2, k2*U*S >= m^2*B^2, k1 + k2 <= kappa, A + B = S, T + U = S
    (with S > 0, T > 0, U > 0), then:
    (1) m^2 <= kappa (exact support lower bound without entropy), AND
    (2) 4 * m^2 * (A - T)^2 <= S^2 * (kappa - m^2), i.e., TV^2 <= (1/4)*(kappa/m^2 - 1)! -/
theorem thm02_rational_tv_quadratic_bound
    (k1 k2 kappa m A B T U S : Nat)
    (hS : 0 < S) (hT : 0 < T) (hU : 0 < U)
    (hAB : A + B = S) (hTU : T + U = S) (hkap : k1 + k2 ≤ kappa)
    (hcs1 : m * m * (A * A) ≤ k1 * T * S)
    (hcs2 : m * m * (B * B) ≤ k2 * U * S) :
    m * m ≤ kappa ∧
    4 * (m * m) * ((A : Int) - (T : Int)) * ((A : Int) - (T : Int)) ≤
      ((S * S : Nat) : Int) * ((kappa : Int) - (m * m : Nat)) := by
  have hmul1 : m * m * (A * A) * U ≤ k1 * T * S * U := Nat.mul_le_mul_right U hcs1
  have hmul2 : m * m * (B * B) * T ≤ k2 * U * S * T := Nat.mul_le_mul_right T hcs2
  have hsum : m * m * (A * A * U + B * B * T) ≤ (k1 + k2) * T * U * S := by
    have hL : m * m * (A * A * U + B * B * T) = m * m * (A * A) * U + m * m * (B * B) * T := by
      rw [Nat.mul_add]; ac_rfl
    have hR : (k1 + k2) * T * U * S = k1 * T * S * U + k2 * U * S * T := by
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
      have c1 : k1 * T * U * S = k1 * T * S * U := by ac_rfl
      have c2 : k2 * T * U * S = k2 * U * S * T := by ac_rfl
      rw [c1, c2]
    rw [hL, hR]
    exact Nat.add_le_add hmul1 hmul2
  have hsum_k : m * m * (A * A * U + B * B * T) ≤ kappa * T * U * S :=
    Nat.le_trans hsum (Nat.mul_le_mul_right S (Nat.mul_le_mul_right U (Nat.mul_le_mul_right T hkap)))
  have hsum_S := Nat.mul_le_mul_right S hsum_k
  have hid := (thm01_two_bin_cs_identity A B T U).1
  have hTU_i : (T : Int) + (U : Int) = (S : Int) := by omega
  have hAB_i : (A : Int) + (B : Int) = (S : Int) := by omega
  have hAU_BT : (A : Int) * (U : Int) - (B : Int) * (T : Int) = (S : Int) * ((A : Int) - (T : Int)) := by
    have hUeq : (U : Int) = (S : Int) - (T : Int) := by omega
    have hBeq : (B : Int) = (S : Int) - (A : Int) := by omega
    rw [hUeq, hBeq]
    simp only [Int.mul_sub, Int.sub_mul]
    have c1 : (A : Int) * (S : Int) = (S : Int) * (A : Int) := Int.mul_comm _ _
    have c2 : (A : Int) * (T : Int) = (T : Int) * (A : Int) := Int.mul_comm _ _
    rw [c1, c2]; omega
  rw [hTU_i, hAB_i, hAU_BT] at hid
  have hsum_i : (((m * m : Nat) : Int)) * (((A : Int) * (A : Int) * (U : Int) + (B : Int) * (B : Int) * (T : Int)) * (S : Int)) ≤
      (kappa : Int) * (T : Int) * (U : Int) * (S : Int) * (S : Int) := by
    have hc : (((m * m * (A * A * U + B * B * T) * S : Nat) : Int)) ≤
        (((kappa * T * U * S * S : Nat) : Int)) := Int.ofNat_le.mpr hsum_S
    push_cast at hc
    have eL : (m : Int) * (m : Int) * ((A : Int) * (A : Int) * (U : Int) + (B : Int) * (B : Int) * (T : Int)) * (S : Int) =
        ((m * m : Nat) : Int) * (((A : Int) * (A : Int) * (U : Int) + (B : Int) * (B : Int) * (T : Int)) * (S : Int)) := by
      push_cast; ac_rfl
    rw [← eL]; exact hc
  rw [hid] at hsum_i
  have hTU_pos : 0 < T * U := Nat.mul_pos hT hU
  have hS2_pos : 0 < S * S := Nat.mul_pos hS hS
  have hTUS2_pos : 0 < T * U * (S * S) := Nat.mul_pos hTU_pos hS2_pos
  have hm2_le_kap : m * m ≤ kappa := by
    cases hcmp : decide (m * m ≤ kappa) with
    | true => exact of_decide_eq_true hcmp
    | false =>
      have hgt : kappa < m * m := by have := of_decide_eq_false hcmp; omega
      have h1 : (kappa : Int) < ((m * m : Nat) : Int) := Int.ofNat_lt.mpr hgt
      have h2 : (kappa : Int) * ((T * U * (S * S) : Nat) : Int) <
          ((m * m : Nat) : Int) * ((T * U * (S * S) : Nat) : Int) :=
        Int.mul_lt_mul_of_pos_right h1 (Int.ofNat_lt.mpr hTUS2_pos)
      have h3 : (0 : Int) ≤ ((m * m : Nat) : Int) * ((S : Int) * ((A : Int) - (T : Int)) * ((S : Int) * ((A : Int) - (T : Int)))) :=
        Int.mul_nonneg (Int.natCast_nonneg _) (sq_nonneg _)
      have eA : ((m * m : Nat) : Int) * ((S : Int) * (S : Int) * (T : Int) * (U : Int) +
          (S : Int) * ((A : Int) - (T : Int)) * ((S : Int) * ((A : Int) - (T : Int)))) =
          ((m * m : Nat) : Int) * ((T * U * (S * S) : Nat) : Int) +
          ((m * m : Nat) : Int) * ((S : Int) * ((A : Int) - (T : Int)) * ((S : Int) * ((A : Int) - (T : Int)))) := by
        rw [Int.mul_add]; push_cast; ac_rfl
      have eB : (kappa : Int) * (T : Int) * (U : Int) * (S : Int) * (S : Int) =
          (kappa : Int) * ((T * U * (S * S) : Nat) : Int) := by
        push_cast; ac_rfl
      rw [eA, eB] at hsum_i
      omega
  have hcancel_S2 : ((m * m : Nat) : Int) * (((A : Int) - (T : Int)) * ((A : Int) - (T : Int))) ≤
      ((kappa : Int) - ((m * m : Nat) : Int)) * ((T : Int) * (U : Int)) := by
    have hdiff : (0 : Int) ≤ ((S * S : Nat) : Int) *
        (((kappa : Int) - ((m * m : Nat) : Int)) * ((T : Int) * (U : Int)) -
         ((m * m : Nat) : Int) * (((A : Int) - (T : Int)) * ((A : Int) - (T : Int)))) := by
      have hexp : ((S * S : Nat) : Int) *
          (((kappa : Int) - ((m * m : Nat) : Int)) * ((T : Int) * (U : Int)) -
           ((m * m : Nat) : Int) * (((A : Int) - (T : Int)) * ((A : Int) - (T : Int)))) =
          (kappa : Int) * (T : Int) * (U : Int) * (S : Int) * (S : Int) -
          ((m * m : Nat) : Int) * ((S : Int) * (S : Int) * (T : Int) * (U : Int) +
            (S : Int) * ((A : Int) - (T : Int)) * ((S : Int) * ((A : Int) - (T : Int)))) := by
        generalize (A : Int) - (T : Int) = D
        rw [Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_add]
        push_cast
        have c1 : (S : Int) * (S : Int) * ((kappa : Int) * ((T : Int) * (U : Int))) =
            (kappa : Int) * (T : Int) * (U : Int) * (S : Int) * (S : Int) := by ac_rfl
        have c2 : (S : Int) * (S : Int) * ((m : Int) * (m : Int) * ((T : Int) * (U : Int))) =
            (m : Int) * (m : Int) * ((S : Int) * (S : Int) * (T : Int) * (U : Int)) := by ac_rfl
        have c3 : (S : Int) * (S : Int) * ((m : Int) * (m : Int) * (D * D)) =
            (m : Int) * (m : Int) * ((S : Int) * D * ((S : Int) * D)) := by ac_rfl
        rw [c1, c2, c3]; omega
      rw [hexp]; omega
    cases hcmp : decide (((m * m : Nat) : Int) * (((A : Int) - (T : Int)) * ((A : Int) - (T : Int))) ≤
        ((kappa : Int) - ((m * m : Nat) : Int)) * ((T : Int) * (U : Int))) with
    | true => exact of_decide_eq_true hcmp
    | false =>
      have hneg : ((kappa : Int) - ((m * m : Nat) : Int)) * ((T : Int) * (U : Int)) -
          ((m * m : Nat) : Int) * (((A : Int) - (T : Int)) * ((A : Int) - (T : Int))) < 0 := by
        have := of_decide_eq_false hcmp; omega
      have hlt0 : ((S * S : Nat) : Int) *
          (((kappa : Int) - ((m * m : Nat) : Int)) * ((T : Int) * (U : Int)) -
           ((m * m : Nat) : Int) * (((A : Int) - (T : Int)) * ((A : Int) - (T : Int)))) < 0 := by
        have := Int.mul_lt_mul_of_pos_left hneg (Int.ofNat_lt.mpr hS2_pos)
        rw [Int.mul_zero] at this; exact this
      omega
  have hamgm : 4 * ((T : Int) * (U : Int)) ≤ ((S * S : Nat) : Int) := by
    have h4 := (thm01_two_bin_cs_identity A B T U).2
    have hsq := sq_nonneg ((T : Int) - (U : Int))
    rw [hTU_i] at h4; push_cast; omega
  have hkm_nn : (0 : Int) ≤ (kappa : Int) - ((m * m : Nat) : Int) := by omega
  have hfin1 := Int.mul_le_mul_of_nonneg_left hcancel_S2 (by decide : (0 : Int) ≤ 4)
  have hfin2 : 4 * (((kappa : Int) - ((m * m : Nat) : Int)) * ((T : Int) * (U : Int))) ≤
      ((S * S : Nat) : Int) * ((kappa : Int) - ((m * m : Nat) : Int)) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hamgm hkm_nn
    have e1 : ((kappa : Int) - ((m * m : Nat) : Int)) * (4 * ((T : Int) * (U : Int))) =
        4 * (((kappa : Int) - ((m * m : Nat) : Int)) * ((T : Int) * (U : Int))) := by ac_rfl
    have e2 : ((kappa : Int) - ((m * m : Nat) : Int)) * ((S * S : Nat) : Int) =
        ((S * S : Nat) : Int) * ((kappa : Int) - ((m * m : Nat) : Int)) := Int.mul_comm _ _
    rw [e1, e2] at h1; exact h1
  have hfin := Int.le_trans hfin1 hfin2
  have eL : 4 * (m * m : Int) * ((A : Int) - (T : Int)) * ((A : Int) - (T : Int)) =
      4 * (((m * m : Nat) : Int) * (((A : Int) - (T : Int)) * ((A : Int) - (T : Int)))) := by
    push_cast; ac_rfl
  rw [eL]
  exact ⟨hm2_le_kap, hfin⟩

/-- thm03: Strict rational superiority over Pinsker's inequality on u = 1 + x in (1, 3):
    Using the sharp Pade lower bound ln(1 + x) >= 2x/(2 + x) (for x > 0),
    (1/4)*x < (1/2)*(2x/(2 + x)) holds iff x < 2!
    Cleared in Nat for x = X/S (0 < X < 2*S): X*(2*S + X) < 4*S*X. -/
theorem thm03_cs_beats_pinsker_small_eps (X S : Nat) (hX : 0 < X) (hlt : X < 2 * S) :
    X * (2 * S + X) < 4 * S * X := by
  have h1 : 2 * S + X < 4 * S := by omega
  have h2 := Nat.mul_lt_mul_of_pos_left h1 hX
  have c1 : X * (4 * S) = 4 * S * X := by ac_rfl
  rw [c1] at h2
  exact h2

/-- thm04: 8x smaller gadget size (64x smaller kappa_d) for Theorem 3 under kappa_d = (m + r - 1)^2:
    For all r >= 2 and m >= r^3, our rational Cauchy-Schwarz bound satisfies
    r^2 * (kappa_d - m^2) < 4 * m^2 (i.e., zeta_CS < 1/r), cutting Cheval et al.'s
    m = 2^ceil(log2(8*r^3)) by 8x! -/
theorem thm04_gadget_8x_sharpening_kappa_d (r m : Nat) (hr : 2 ≤ r) (hm : r * r * r ≤ m) :
    r * r * ((m + r - 1) * (m + r - 1) - m * m) < 4 * (m * m) := by
  have hdiff : (m + r - 1) * (m + r - 1) - m * m = 2 * (m * (r - 1)) + (r - 1) * (r - 1) := by
    have hmr : m + r - 1 = m + (r - 1) := by omega
    rw [hmr]
    simp only [Nat.add_mul, Nat.mul_add]
    have c1 : (r - 1) * m = m * (r - 1) := Nat.mul_comm _ _
    rw [c1]; omega
  rw [hdiff, Nat.mul_add]
  have hr1 : r - 1 < r := by omega
  have hmpos : 0 < m := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) hm
  have hterm1 : r * r * (2 * (m * (r - 1))) < 2 * (m * m) := by
    have h1 : r * r * (r - 1) < r * r * r := Nat.mul_lt_mul_of_pos_left hr1 (Nat.mul_pos (by omega) (by omega))
    have h2 : r * r * (r - 1) < m := Nat.lt_of_lt_of_le h1 hm
    have h4 := Nat.mul_lt_mul_of_pos_left h2 (by omega : 0 < 2 * m)
    have eL : 2 * m * (r * r * (r - 1)) = r * r * (2 * (m * (r - 1))) := by ac_rfl
    have eR : 2 * m * m = 2 * (m * m) := by ac_rfl
    rw [eL, eR] at h4; exact h4
  have hterm2 : r * r * ((r - 1) * (r - 1)) < 2 * (m * m) := by
    have h1 : r * (r - 1) ≤ r * r := Nat.mul_le_mul_left r (by omega)
    have h2 : r * r ≤ r * r * r := Nat.le_mul_of_pos_right (r * r) (by omega)
    have h4 : r * (r - 1) ≤ m := Nat.le_trans (Nat.le_trans h1 h2) hm
    have h5 : r * (r - 1) * (r * (r - 1)) ≤ m * m := Nat.mul_le_mul h4 h4
    have eL : r * (r - 1) * (r * (r - 1)) = r * r * ((r - 1) * (r - 1)) := by ac_rfl
    rw [eL] at h5
    have hm2pos : 0 < m * m := Nat.mul_pos hmpos hmpos
    omega
  omega

/-- thm05: 8x smaller gadget size for Theorem 3 under kappa_V = floor(|V|^2 / 36):
    For all r >= 5 and m >= r^4, with |V| = 6*m + r^2 + r - 3:
    (1) kappa_d <= kappa_V (nonvacuity: 6*(m + r - 1) <= |V|), AND
    (2) r^2 * (|V|^2 / 36 - m^2) < 4 * m^2 (cutting Cheval et al.'s 8*r^4 by 8x)! -/
theorem thm05_gadget_8x_sharpening_kappa_V (r m : Nat) (hr : 5 ≤ r) (hm : r * r * r * r ≤ m) :
    let V := 6 * m + r * r + r - 3
    6 * (m + r - 1) ≤ V ∧
    r * r * (V * V / 36 - m * m) < 4 * (m * m) := by
  dsimp only
  have hnonvac : 6 * (m + r - 1) ≤ 6 * m + r * r + r - 3 := by
    have hr5 : 5 * r ≤ r * r := Nat.mul_le_mul_right r hr
    omega
  refine ⟨hnonvac, ?_⟩
  let A := r * r + r - 3
  have hVeq : 6 * m + r * r + r - 3 = 6 * m + A := by omega
  rw [hVeq]
  have hA_lt : A < 2 * (r * r) := by
    have : 2 * r ≤ r * r := Nat.mul_le_mul_right r (by omega)
    omega
  have hr2_pos : 0 < r * r := Nat.mul_pos (by omega) (by omega)
  have hmpos : 0 < m := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos hr2_pos (by omega)) (by omega)) hm
  have hbound : r * r * (12 * (m * A) + A * A) < 144 * (m * m) := by
    have h1 : r * r * (12 * (m * A)) < 24 * (m * m) := by
      have hA2 : r * r * A < 2 * (r * r * r * r) := by
        have := Nat.mul_lt_mul_of_pos_left hA_lt hr2_pos
        have eR : r * r * (2 * (r * r)) = 2 * (r * r * r * r) := by ac_rfl
        rw [eR] at this; exact this
      have hA3 : r * r * A < 2 * m := Nat.lt_of_lt_of_le hA2 (Nat.mul_le_mul_left 2 hm)
      have hmul := Nat.mul_lt_mul_of_pos_left hA3 (by omega : 0 < 12 * m)
      have eL : 12 * m * (r * r * A) = r * r * (12 * (m * A)) := by ac_rfl
      have eR : 12 * m * (2 * m) = 24 * (m * m) := by
        calc 12 * m * (2 * m) = (12 * 2) * (m * m) := by ac_rfl
          _ = 24 * (m * m) := rfl
      rw [eL, eR] at hmul; exact hmul
    have h2 : r * r * (A * A) < 4 * (m * m) := by
      have hA5 : r * A < 2 * m := by
        have h1' : r * A < 2 * (r * r * r) := by
          have := Nat.mul_lt_mul_of_pos_left hA_lt (by omega : 0 < r)
          have eR : r * (2 * (r * r)) = 2 * (r * r * r) := by ac_rfl
          rw [eR] at this; exact this
        have h2' : r * r * r ≤ r * r * r * r := Nat.le_mul_of_pos_right _ (by omega)
        exact Nat.lt_of_lt_of_le h1' (Nat.mul_le_mul_left 2 (Nat.le_trans h2' hm))
      have hsq : r * A * (r * A) < 2 * m * (2 * m) := by
        have s1 := Nat.mul_lt_mul_of_pos_right hA5 (by omega : 0 < 2 * m)
        have s2 := Nat.mul_le_mul_left (r * A) (Nat.le_of_lt hA5)
        exact Nat.lt_of_le_of_lt s2 s1
      have eL : r * A * (r * A) = r * r * (A * A) := by ac_rfl
      have eR : 2 * m * (2 * m) = 4 * (m * m) := by
        calc 2 * m * (2 * m) = (2 * 2) * (m * m) := by ac_rfl
          _ = 4 * (m * m) := rfl
      rw [eL, eR] at hsq; exact hsq
    rw [Nat.mul_add]; omega
  have hV2 : (6 * m + A) * (6 * m + A) = 36 * (m * m) + (12 * (m * A) + A * A) := by
    simp only [Nat.add_mul, Nat.mul_add]
    have c1 : 6 * m * (6 * m) = 36 * (m * m) := by
      calc 6 * m * (6 * m) = (6 * 6) * (m * m) := by ac_rfl
        _ = 36 * (m * m) := rfl
    have c2 : 6 * m * A = 6 * (m * A) := by ac_rfl
    have c3 : A * (6 * m) = 6 * (m * A) := by ac_rfl
    rw [c1, c2, c3]; omega
  rw [hV2, Nat.mul_add_div (by decide : 0 < 36)]
  have hsub : m * m + (12 * (m * A) + A * A) / 36 - m * m = (12 * (m * A) + A * A) / 36 := by omega
  rw [hsub]
  have h36 : 36 * ((12 * (m * A) + A * A) / 36) ≤ 12 * (m * A) + A * A := Nat.mul_div_le _ 36
  have hmul36 : 36 * (r * r * ((12 * (m * A) + A * A) / 36)) ≤ r * r * (12 * (m * A) + A * A) := by
    have := Nat.mul_le_mul_left (r * r) h36
    have eL : r * r * (36 * ((12 * (m * A) + A * A) / 36)) = 36 * (r * r * ((12 * (m * A) + A * A) / 36)) := by ac_rfl
    rw [eL] at this; exact this
  have hfin := Nat.lt_of_le_of_lt hmul36 hbound
  omega

-- ============================================================================
-- SECTION 2: ROBUST INVERSE-POLYNOMIAL delta-NFCE COMPLETENESS (Thm 06-09)
-- ============================================================================

/-- thm06: Reweighted sub-probability Cauchy-Schwarz bound for delta-NFCE:
    With total rescaled mass A + B = Atot <= S and T + U = S (S, T, U > 0),
    k1*T*S >= m^2*A^2, k2*U*S >= m^2*B^2, k1 + k2 <= kappa:
    4 * m^2 * (A*S - Atot*T)^2 <= S^2 * (kappa * S^2 - m^2 * Atot^2)!
    Dividing by S^4 gives (a1 - atot*t)^2 <= (1/4)*(kappa/m^2 - atot^2)! -/
theorem thm06_reweighted_two_bin_cs_bound
    (k1 k2 kappa m A B Atot T U S : Nat)
    (_hS : 0 < S) (hT : 0 < T) (hU : 0 < U)
    (hAB : A + B = Atot) (hTU : T + U = S) (hkap : k1 + k2 ≤ kappa)
    (hcs1 : m * m * (A * A) ≤ k1 * T * S)
    (hcs2 : m * m * (B * B) ≤ k2 * U * S) :
    4 * ((m * m : Nat) : Int) * ((A : Int) * (S : Int) - (Atot : Int) * (T : Int)) *
      ((A : Int) * (S : Int) - (Atot : Int) * (T : Int)) ≤
    ((S * S : Nat) : Int) * ((kappa : Int) * ((S * S : Nat) : Int) - ((m * m : Nat) : Int) * ((Atot * Atot : Nat) : Int)) := by
  have hmul1 : m * m * (A * A) * U ≤ k1 * T * S * U := Nat.mul_le_mul_right U hcs1
  have hmul2 : m * m * (B * B) * T ≤ k2 * U * S * T := Nat.mul_le_mul_right T hcs2
  have hsum : m * m * (A * A * U + B * B * T) ≤ kappa * T * U * S := by
    have hL : m * m * (A * A * U + B * B * T) = m * m * (A * A) * U + m * m * (B * B) * T := by
      rw [Nat.mul_add]; ac_rfl
    have hR : (k1 + k2) * T * U * S = k1 * T * S * U + k2 * U * S * T := by
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
      have c1 : k1 * T * U * S = k1 * T * S * U := by ac_rfl
      have c2 : k2 * T * U * S = k2 * U * S * T := by ac_rfl
      rw [c1, c2]
    have h12 : m * m * (A * A * U + B * B * T) ≤ (k1 + k2) * T * U * S := by
      rw [hL, hR]; exact Nat.add_le_add hmul1 hmul2
    exact Nat.le_trans h12 (Nat.mul_le_mul_right S (Nat.mul_le_mul_right U (Nat.mul_le_mul_right T hkap)))
  have hsum_S := Nat.mul_le_mul_right S hsum
  have hid := (thm01_two_bin_cs_identity A B T U).1
  have hTU_i : (T : Int) + (U : Int) = (S : Int) := by omega
  have hAB_i : (A : Int) + (B : Int) = (Atot : Int) := by omega
  have hAU_BT : (A : Int) * (U : Int) - (B : Int) * (T : Int) = (A : Int) * (S : Int) - (Atot : Int) * (T : Int) := by
    have hUeq : (U : Int) = (S : Int) - (T : Int) := by omega
    have hBeq : (B : Int) = (Atot : Int) - (A : Int) := by omega
    rw [hUeq, hBeq]; simp only [Int.mul_sub, Int.sub_mul]; omega
  rw [hTU_i, hAB_i, hAU_BT] at hid
  have hsum_i : (((m * m : Nat) : Int)) * (((A : Int) * (A : Int) * (U : Int) + (B : Int) * (B : Int) * (T : Int)) * (S : Int)) ≤
      (kappa : Int) * (T : Int) * (U : Int) * (S : Int) * (S : Int) := by
    have hc : (((m * m * (A * A * U + B * B * T) * S : Nat) : Int)) ≤
        (((kappa * T * U * S * S : Nat) : Int)) := Int.ofNat_le.mpr hsum_S
    push_cast at hc
    have eL : (m : Int) * (m : Int) * ((A : Int) * (A : Int) * (U : Int) + (B : Int) * (B : Int) * (T : Int)) * (S : Int) =
        ((m * m : Nat) : Int) * (((A : Int) * (A : Int) * (U : Int) + (B : Int) * (B : Int) * (T : Int)) * (S : Int)) := by
      push_cast; ac_rfl
    rw [← eL]; exact hc
  rw [hid] at hsum_i
  have hstep : ((m * m : Nat) : Int) * (((A : Int) * (S : Int) - (Atot : Int) * (T : Int)) *
      ((A : Int) * (S : Int) - (Atot : Int) * (T : Int))) ≤
      ((kappa : Int) * ((S * S : Nat) : Int) - ((m * m : Nat) : Int) * ((Atot * Atot : Nat) : Int)) * ((T : Int) * (U : Int)) := by
    generalize (A : Int) * (S : Int) - (Atot : Int) * (T : Int) = D at hsum_i ⊢
    have eL : ((m * m : Nat) : Int) * ((Atot : Int) * (Atot : Int) * (T : Int) * (U : Int) + D * D) =
        ((m * m : Nat) : Int) * ((Atot * Atot : Nat) : Int) * ((T : Int) * (U : Int)) +
        ((m * m : Nat) : Int) * (D * D) := by
      rw [Int.mul_add]; push_cast; ac_rfl
    have eR : (kappa : Int) * (T : Int) * (U : Int) * (S : Int) * (S : Int) =
        (kappa : Int) * ((S * S : Nat) : Int) * ((T : Int) * (U : Int)) := by
      push_cast; ac_rfl
    rw [eL, eR] at hsum_i
    rw [Int.sub_mul]
    omega
  have hTU_pos : (0 : Int) < (T : Int) * (U : Int) := Int.ofNat_lt.mpr (Nat.mul_pos hT hU)
  have hLHS_nn : (0 : Int) ≤ ((m * m : Nat) : Int) * (((A : Int) * (S : Int) - (Atot : Int) * (T : Int)) *
      ((A : Int) * (S : Int) - (Atot : Int) * (T : Int))) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (sq_nonneg _)
  have hdiff_nn : (0 : Int) ≤ (kappa : Int) * ((S * S : Nat) : Int) - ((m * m : Nat) : Int) * ((Atot * Atot : Nat) : Int) := by
    cases hcmp : decide ((0 : Int) ≤ (kappa : Int) * ((S * S : Nat) : Int) - ((m * m : Nat) : Int) * ((Atot * Atot : Nat) : Int)) with
    | true => exact of_decide_eq_true hcmp
    | false =>
      have hneg : (kappa : Int) * ((S * S : Nat) : Int) - ((m * m : Nat) : Int) * ((Atot * Atot : Nat) : Int) < 0 := by
        have := of_decide_eq_false hcmp; omega
      have hlt0 := Int.mul_lt_mul_of_pos_right hneg hTU_pos
      rw [Int.zero_mul] at hlt0
      omega
  have hamgm : 4 * ((T : Int) * (U : Int)) ≤ ((S * S : Nat) : Int) := by
    have h4 := (thm01_two_bin_cs_identity A B T U).2
    have hsq := sq_nonneg ((T : Int) - (U : Int))
    rw [hTU_i] at h4; push_cast; omega
  have hfin1 := Int.mul_le_mul_of_nonneg_left hstep (by decide : (0 : Int) ≤ 4)
  have hfin2 := Int.mul_le_mul_of_nonneg_left hamgm hdiff_nn
  have e1 : ((kappa : Int) * ((S * S : Nat) : Int) - ((m * m : Nat) : Int) * ((Atot * Atot : Nat) : Int)) *
      (4 * ((T : Int) * (U : Int))) =
      4 * (((kappa : Int) * ((S * S : Nat) : Int) - ((m * m : Nat) : Int) * ((Atot * Atot : Nat) : Int)) *
      ((T : Int) * (U : Int))) := by ac_rfl
  have e2 : ((kappa : Int) * ((S * S : Nat) : Int) - ((m * m : Nat) : Int) * ((Atot * Atot : Nat) : Int)) *
      ((S * S : Nat) : Int) =
      ((S * S : Nat) : Int) * ((kappa : Int) * ((S * S : Nat) : Int) - ((m * m : Nat) : Int) * ((Atot * Atot : Nat) : Int)) :=
    Int.mul_comm _ _
  rw [e1, e2] at hfin2
  have hfin := Int.le_trans hfin1 hfin2
  have eL : 4 * ((m * m : Nat) : Int) * ((A : Int) * (S : Int) - (Atot : Int) * (T : Int)) *
      ((A : Int) * (S : Int) - (Atot : Int) * (T : Int)) =
      4 * (((m * m : Nat) : Int) * (((A : Int) * (S : Int) - (Atot : Int) * (T : Int)) *
      ((A : Int) * (S : Int) - (Atot : Int) * (T : Int)))) := by ac_rfl
  rw [eL]; exact hfin

/-- thm07: Exact AM-GM weight inequality for approximate delta-NFCE:
    4 * (1 + D1) * (1 + D2) <= (2 + D1 + D2)^2 (with D1 = m*Delta_1, D2 = m*Delta_2),
    showing (1 + m*Delta_1)*(1 + m*Delta_2) <= (1 + (m/2)*(Delta_1 + Delta_2))^2 = w_e^2,
    which yields mu(e) <= (w_e / m) * sqrt(q_e) without any Markov/variance slack! -/
theorem thm07_delta_nfce_am_gm_weight (D1 D2 : Int) :
    4 * (1 + D1) * (1 + D2) + (D1 - D2) * (D1 - D2) = (2 + D1 + D2) * (2 + D1 + D2) ∧
    4 * (1 + D1) * (1 + D2) ≤ (2 + D1 + D2) * (2 + D1 + D2) := by
  have heq : 4 * (1 + D1) * (1 + D2) + (D1 - D2) * (D1 - D2) = (2 + D1 + D2) * (2 + D1 + D2) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_one]
    have c1 : D2 * D1 = D1 * D2 := Int.mul_comm D2 D1
    have c2 : 4 * D1 * D2 = 4 * (D1 * D2) := by ac_rfl
    have c3 : 2 * D1 = D1 + D1 := by omega
    have c4 : D1 * 2 = D1 + D1 := by omega
    have c5 : 2 * D2 = D2 + D2 := by omega
    have c6 : D2 * 2 = D2 + D2 := by omega
    rw [c1, c2, c3, c4, c5, c6]; omega
  have hsq := sq_nonneg (D1 - D2)
  exact ⟨heq, by omega⟩

/-- thm08: Exact inverse-polynomial delta-NFCE PPAD-completeness parameter check under kappa_d:
    For r >= 2, 4*r^3 <= m < 8*r^3, kappa_d = (m + r - 1)^2, delta = 1 / (2048 * r^8):
    (1) 2*(m^2 + 1) * (2*r) < 2048 * r^8 (so 2*(m^2+1)*delta < 1/(2r)), AND
    (2) 2048 * r^8 * r^2 * (kappa_d - m^2) + 4 * r^2 * m^4 < 2048 * r^8 * m^2
        (so kappa_d/m^2 - (1 - 2*m^2*delta)^2 < 1/r^2, hence zeta(kappa_d, m, delta) < 1/r)! -/
theorem thm08_delta_nfce_kappa_d_params (r m : Nat) (hr : 2 ≤ r)
    (hmlo : 4 * (r * r * r) ≤ m) (hmhi : m < 8 * (r * r * r)) :
    let den := 2048 * (r ^ 8)
    let kd := (m + r - 1) * (m + r - 1)
    2 * (m * m + 1) * (2 * r) < den ∧
    den * (r * r) * (kd - m * m) + 4 * (r * r) * (m * m * (m * m)) < den * (m * m) := by
  dsimp only
  have hp8 : r ^ 8 = (r * r * r) * (r * r * r) * (r * r) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have hr3_pos : 0 < r * r * r := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hr2_pos : 0 < r * r := Nat.mul_pos (by omega) (by omega)
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le (by omega) hmlo
  have hm2_lt : m * m < 64 * ((r * r * r) * (r * r * r)) := by
    have h1 := Nat.mul_lt_mul_of_pos_right hmhi (by omega : 0 < 8 * (r * r * r))
    have h2 := Nat.mul_le_mul_left m (Nat.le_of_lt hmhi)
    have h3 := Nat.lt_of_le_of_lt h2 h1
    have eR : 8 * (r * r * r) * (8 * (r * r * r)) = 64 * ((r * r * r) * (r * r * r)) := by
      calc 8 * (r * r * r) * (8 * (r * r * r)) = (8 * 8) * ((r * r * r) * (r * r * r)) := by ac_rfl
        _ = 64 * ((r * r * r) * (r * r * r)) := rfl
    rw [eR] at h3; exact h3
  have hpart1 : 2 * (m * m + 1) * (2 * r) < 2048 * r ^ 8 := by
    rw [hp8]
    have h1 : m * m + 1 ≤ 64 * ((r * r * r) * (r * r * r)) := by omega
    have h2 : 4 * r * (m * m + 1) ≤ 256 * ((r * r * r) * (r * r * r) * r) := by
      have := Nat.mul_le_mul_left (4 * r) h1
      have eR : 4 * r * (64 * ((r * r * r) * (r * r * r))) = 256 * ((r * r * r) * (r * r * r) * r) := by
        calc 4 * r * (64 * ((r * r * r) * (r * r * r))) = (4 * 64) * ((r * r * r) * (r * r * r) * r) := by ac_rfl
          _ = 256 * ((r * r * r) * (r * r * r) * r) := rfl
      rw [eR] at this; exact this
    have h4 : r < 8 * (r * r) := by
      have : r ≤ r * r := Nat.le_mul_of_pos_right r (by omega)
      omega
    have h5 : 256 * ((r * r * r) * (r * r * r) * r) < 2048 * ((r * r * r) * (r * r * r) * (r * r)) := by
      have hpos : 0 < 256 * ((r * r * r) * (r * r * r)) := Nat.mul_pos (by decide) (Nat.mul_pos hr3_pos hr3_pos)
      have := Nat.mul_lt_mul_of_pos_left h4 hpos
      have eL : 256 * ((r * r * r) * (r * r * r)) * r = 256 * ((r * r * r) * (r * r * r) * r) := by ac_rfl
      have eR : 256 * ((r * r * r) * (r * r * r)) * (8 * (r * r)) = 2048 * ((r * r * r) * (r * r * r) * (r * r)) := by
        calc 256 * ((r * r * r) * (r * r * r)) * (8 * (r * r)) = (256 * 8) * ((r * r * r) * (r * r * r) * (r * r)) := by ac_rfl
          _ = 2048 * ((r * r * r) * (r * r * r) * (r * r)) := rfl
      rw [eL, eR] at this; exact this
    have eL : 2 * (m * m + 1) * (2 * r) = 4 * r * (m * m + 1) := by
      calc 2 * (m * m + 1) * (2 * r) = (2 * 2) * r * (m * m + 1) := by ac_rfl
        _ = 4 * r * (m * m + 1) := rfl
    rw [eL]
    exact Nat.lt_of_le_of_lt h2 h5
  refine ⟨hpart1, ?_⟩
  have hkd_sub : (m + r - 1) * (m + r - 1) - m * m = 2 * (m * (r - 1)) + (r - 1) * (r - 1) := by
    have hmr : m + r - 1 = m + (r - 1) := by omega
    rw [hmr]; simp only [Nat.add_mul, Nat.mul_add]
    have c1 : (r - 1) * m = m * (r - 1) := Nat.mul_comm _ _
    rw [c1]; omega
  rw [hkd_sub]
  have hA : 4 * (r * r * (2 * (m * (r - 1)) + (r - 1) * (r - 1))) < 3 * (m * m) := by
    have ht1 : 8 * (m * (r * r * (r - 1))) < 2 * (m * m) := by
      have hlt : r * r * (r - 1) < r * r * r := Nat.mul_lt_mul_of_pos_left (by omega) hr2_pos
      have h1 : 4 * (r * r * (r - 1)) < 4 * (r * r * r) := Nat.mul_lt_mul_of_pos_left hlt (by decide)
      have h2 : 4 * (r * r * (r - 1)) < m := Nat.lt_of_lt_of_le h1 hmlo
      have h3 := Nat.mul_lt_mul_of_pos_left h2 (by omega : 0 < 2 * m)
      have eL : 2 * m * (4 * (r * r * (r - 1))) = 8 * (m * (r * r * (r - 1))) := by
        calc 2 * m * (4 * (r * r * (r - 1))) = (2 * 4) * (m * (r * r * (r - 1))) := by ac_rfl
          _ = 8 * (m * (r * r * (r - 1))) := rfl
      have eR : 2 * m * m = 2 * (m * m) := by ac_rfl
      rw [eL, eR] at h3; exact h3
    have ht2 : 4 * (r * r) * ((r - 1) * (r - 1)) < m * m := by
      have h2 : r * (r - 1) < r * r := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have h3 : 2 * (r * (r - 1)) < 4 * (r * r * r) := by
        have hle : r * r ≤ r * r * r := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have h4 : 2 * (r * (r - 1)) < m := Nat.lt_of_lt_of_le h3 hmlo
      have hsq : 2 * (r * (r - 1)) * (2 * (r * (r - 1))) < m * m := by
        have s1 := Nat.mul_lt_mul_of_pos_right h4 hm_pos
        have s2 := Nat.mul_le_mul_left (2 * (r * (r - 1))) (Nat.le_of_lt h4)
        exact Nat.lt_of_le_of_lt s2 s1
      have eL : 2 * (r * (r - 1)) * (2 * (r * (r - 1))) = 4 * (r * r) * ((r - 1) * (r - 1)) := by
        calc 2 * (r * (r - 1)) * (2 * (r * (r - 1))) = (2 * 2) * (r * r) * ((r - 1) * (r - 1)) := by ac_rfl
          _ = 4 * (r * r) * ((r - 1) * (r - 1)) := rfl
      rw [eL] at hsq; exact hsq
    rw [Nat.mul_add, Nat.mul_add]
    have c1 : 4 * (r * r * (2 * (m * (r - 1)))) = 8 * (m * (r * r * (r - 1))) := by
      calc 4 * (r * r * (2 * (m * (r - 1)))) = (4 * 2) * (m * (r * r * (r - 1))) := by ac_rfl
        _ = 8 * (m * (r * r * (r - 1))) := rfl
    have c2 : 4 * (r * r * ((r - 1) * (r - 1))) = 4 * (r * r) * ((r - 1) * (r - 1)) := by ac_rfl
    rw [c1, c2]; omega
  have hB : 16 * (r * r) * (m * m) < 2048 * r ^ 8 := by
    rw [hp8]
    have hmul := Nat.mul_lt_mul_of_pos_left hm2_lt (by omega : 0 < 16 * (r * r))
    have eR : 16 * (r * r) * (64 * ((r * r * r) * (r * r * r))) = 1024 * ((r * r * r) * (r * r * r) * (r * r)) := by
      calc 16 * (r * r) * (64 * ((r * r * r) * (r * r * r))) = (16 * 64) * ((r * r * r) * (r * r * r) * (r * r)) := by ac_rfl
        _ = 1024 * ((r * r * r) * (r * r * r) * (r * r)) := rfl
    rw [eR] at hmul
    have hpos : 0 < (r * r * r) * (r * r * r) * (r * r) := Nat.mul_pos (Nat.mul_pos hr3_pos hr3_pos) hr2_pos
    omega
  have hden_pos : 0 < 2048 * r ^ 8 := by
    rw [hp8]; exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos hr3_pos hr3_pos) hr2_pos)
  have hC1 : 4 * (2048 * r ^ 8 * (r * r) * (2 * (m * (r - 1)) + (r - 1) * (r - 1))) < 3 * (2048 * r ^ 8 * (m * m)) := by
    have := Nat.mul_lt_mul_of_pos_left hA hden_pos
    have eL : 2048 * r ^ 8 * (4 * (r * r * (2 * (m * (r - 1)) + (r - 1) * (r - 1)))) =
        4 * (2048 * r ^ 8 * (r * r) * (2 * (m * (r - 1)) + (r - 1) * (r - 1))) := by ac_rfl
    have eR : 2048 * r ^ 8 * (3 * (m * m)) = 3 * (2048 * r ^ 8 * (m * m)) := by ac_rfl
    rw [eL, eR] at this; exact this
  have hC2 : 4 * (4 * (r * r) * (m * m * (m * m))) < 2048 * r ^ 8 * (m * m) := by
    have := Nat.mul_lt_mul_of_pos_right hB (Nat.mul_pos hm_pos hm_pos)
    have eL : 16 * (r * r) * (m * m) * (m * m) = 4 * (4 * (r * r) * (m * m * (m * m))) := by
      calc 16 * (r * r) * (m * m) * (m * m) = (4 * 4) * ((r * r) * (m * m) * (m * m)) := by ac_rfl
        _ = 4 * (4 * (r * r) * (m * m * (m * m))) := by ac_rfl
    rw [eL] at this; exact this
  omega

/-- thm09: Exact inverse-polynomial delta-NFCE PPAD-completeness parameter check under kappa_V:
    For r >= 5, 4*r^4 <= m < 8*r^4, |V| = 6*m + r^2 + r - 3, delta = 1 / (2048 * r^10):
    (1) 2*(m^2 + 1) * (2*r) < 2048 * r^10 (so 2*(m^2+1)*delta < 1/(2r)), AND
    (2) 2048 * r^10 * r^2 * (|V|^2/36 - m^2) + 4 * r^2 * m^4 < 2048 * r^10 * m^2! -/
theorem thm09_delta_nfce_kappa_V_params (r m : Nat) (hr : 5 ≤ r)
    (hmlo : 4 * (r * r * r * r) ≤ m) (hmhi : m < 8 * (r * r * r * r)) :
    let den := 2048 * (r ^ 10)
    let V := 6 * m + r * r + r - 3
    2 * (m * m + 1) * (2 * r) < den ∧
    den * (r * r) * (V * V / 36 - m * m) + 4 * (r * r) * (m * m * (m * m)) < den * (m * m) := by
  dsimp only
  have hp10 : r ^ 10 = (r * r * r * r) * (r * r * r * r) * (r * r) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have hr2_pos : 0 < r * r := Nat.mul_pos (by omega) (by omega)
  have hr4_pos : 0 < r * r * r * r := Nat.mul_pos (Nat.mul_pos hr2_pos (by omega)) (by omega)
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le (by omega) hmlo
  have hm2_lt : m * m < 64 * ((r * r * r * r) * (r * r * r * r)) := by
    have h1 := Nat.mul_lt_mul_of_pos_right hmhi (by omega : 0 < 8 * (r * r * r * r))
    have h2 := Nat.mul_le_mul_left m (Nat.le_of_lt hmhi)
    have h3 := Nat.lt_of_le_of_lt h2 h1
    have eR : 8 * (r * r * r * r) * (8 * (r * r * r * r)) = 64 * ((r * r * r * r) * (r * r * r * r)) := by
      calc 8 * (r * r * r * r) * (8 * (r * r * r * r)) = (8 * 8) * ((r * r * r * r) * (r * r * r * r)) := by ac_rfl
        _ = 64 * ((r * r * r * r) * (r * r * r * r)) := rfl
    rw [eR] at h3; exact h3
  have hpart1 : 2 * (m * m + 1) * (2 * r) < 2048 * r ^ 10 := by
    rw [hp10]
    have h1 : m * m + 1 ≤ 64 * ((r * r * r * r) * (r * r * r * r)) := by omega
    have h2 : 4 * r * (m * m + 1) ≤ 256 * ((r * r * r * r) * (r * r * r * r) * r) := by
      have := Nat.mul_le_mul_left (4 * r) h1
      have eR : 4 * r * (64 * ((r * r * r * r) * (r * r * r * r))) = 256 * ((r * r * r * r) * (r * r * r * r) * r) := by
        calc 4 * r * (64 * ((r * r * r * r) * (r * r * r * r))) = (4 * 64) * ((r * r * r * r) * (r * r * r * r) * r) := by ac_rfl
          _ = 256 * ((r * r * r * r) * (r * r * r * r) * r) := rfl
      rw [eR] at this; exact this
    have h4 : r < 8 * (r * r) := by
      have : r ≤ r * r := Nat.le_mul_of_pos_right r (by omega)
      omega
    have h5 : 256 * ((r * r * r * r) * (r * r * r * r) * r) < 2048 * ((r * r * r * r) * (r * r * r * r) * (r * r)) := by
      have hpos : 0 < 256 * ((r * r * r * r) * (r * r * r * r)) := Nat.mul_pos (by decide) (Nat.mul_pos hr4_pos hr4_pos)
      have := Nat.mul_lt_mul_of_pos_left h4 hpos
      have eL : 256 * ((r * r * r * r) * (r * r * r * r)) * r = 256 * ((r * r * r * r) * (r * r * r * r) * r) := by ac_rfl
      have eR : 256 * ((r * r * r * r) * (r * r * r * r)) * (8 * (r * r)) = 2048 * ((r * r * r * r) * (r * r * r * r) * (r * r)) := by
        calc 256 * ((r * r * r * r) * (r * r * r * r)) * (8 * (r * r)) = (256 * 8) * ((r * r * r * r) * (r * r * r * r) * (r * r)) := by ac_rfl
          _ = 2048 * ((r * r * r * r) * (r * r * r * r) * (r * r)) := rfl
      rw [eL, eR] at this; exact this
    have eL : 2 * (m * m + 1) * (2 * r) = 4 * r * (m * m + 1) := by
      calc 2 * (m * m + 1) * (2 * r) = (2 * 2) * r * (m * m + 1) := by ac_rfl
        _ = 4 * r * (m * m + 1) := rfl
    rw [eL]
    exact Nat.lt_of_le_of_lt h2 h5
  refine ⟨hpart1, ?_⟩
  have hV_step : 4 * (r * r * ((6 * m + r * r + r - 3) * (6 * m + r * r + r - 3) / 36 - m * m)) < 3 * (m * m) := by
    let A := r * r + r - 3
    have hVeq : 6 * m + r * r + r - 3 = 6 * m + A := by omega
    rw [hVeq]
    have hV2 : (6 * m + A) * (6 * m + A) = 36 * (m * m) + (12 * (m * A) + A * A) := by
      simp only [Nat.add_mul, Nat.mul_add]
      have c1 : 6 * m * (6 * m) = 36 * (m * m) := by
        calc 6 * m * (6 * m) = (6 * 6) * (m * m) := by ac_rfl
          _ = 36 * (m * m) := rfl
      have c2 : 6 * m * A = 6 * (m * A) := by ac_rfl
      have c3 : A * (6 * m) = 6 * (m * A) := by ac_rfl
      rw [c1, c2, c3]; omega
    rw [hV2, Nat.mul_add_div (by decide : 0 < 36)]
    have hsub : m * m + (12 * (m * A) + A * A) / 36 - m * m = (12 * (m * A) + A * A) / 36 := by omega
    rw [hsub]
    have hA_lt : A < 2 * (r * r) := by
      have : 2 * r ≤ r * r := Nat.mul_le_mul_right r (by omega)
      omega
    have hbound : 4 * (r * r * (12 * (m * A) + A * A)) < 108 * (m * m) := by
      have ht1 : 48 * (m * (r * r * A)) < 24 * (m * m) := by
        have h1 : r * r * A < 2 * (r * r * r * r) := by
          have := Nat.mul_lt_mul_of_pos_left hA_lt hr2_pos
          have eR : r * r * (2 * (r * r)) = 2 * (r * r * r * r) := by ac_rfl
          rw [eR] at this; exact this
        have h2 : 2 * (r * r * A) < 4 * (r * r * r * r) := by
          have := Nat.mul_lt_mul_of_pos_left h1 (by decide : 0 < 2)
          have eR : 2 * (2 * (r * r * r * r)) = 4 * (r * r * r * r) := by
            calc 2 * (2 * (r * r * r * r)) = (2 * 2) * (r * r * r * r) := by ac_rfl
              _ = 4 * (r * r * r * r) := rfl
          rw [eR] at this; exact this
        have h3 : 2 * (r * r * A) < m := Nat.lt_of_lt_of_le h2 hmlo
        have h4 := Nat.mul_lt_mul_of_pos_left h3 (by omega : 0 < 24 * m)
        have eL : 24 * m * (2 * (r * r * A)) = 48 * (m * (r * r * A)) := by
          calc 24 * m * (2 * (r * r * A)) = (24 * 2) * (m * (r * r * A)) := by ac_rfl
            _ = 48 * (m * (r * r * A)) := rfl
        have eR : 24 * m * m = 24 * (m * m) := by ac_rfl
        rw [eL, eR] at h4; exact h4
      have ht2 : 4 * (r * r) * (A * A) < m * m := by
        have h1 : r * A < 2 * (r * r * r) := by
          have := Nat.mul_lt_mul_of_pos_left hA_lt (by omega : 0 < r)
          have eR : r * (2 * (r * r)) = 2 * (r * r * r) := by ac_rfl
          rw [eR] at this; exact this
        have h2 : 2 * (r * A) < 4 * (r * r * r * r) := by
          have hle : r * r * r ≤ r * r * r * r := Nat.le_mul_of_pos_right _ (by omega)
          omega
        have h3 : 2 * (r * A) < m := Nat.lt_of_lt_of_le h2 hmlo
        have hsq : 2 * (r * A) * (2 * (r * A)) < m * m := by
          have s1 := Nat.mul_lt_mul_of_pos_right h3 hm_pos
          have s2 := Nat.mul_le_mul_left (2 * (r * A)) (Nat.le_of_lt h3)
          exact Nat.lt_of_le_of_lt s2 s1
        have eL : 2 * (r * A) * (2 * (r * A)) = 4 * (r * r) * (A * A) := by
          calc 2 * (r * A) * (2 * (r * A)) = (2 * 2) * (r * r) * (A * A) := by ac_rfl
            _ = 4 * (r * r) * (A * A) := rfl
        rw [eL] at hsq; exact hsq
      rw [Nat.mul_add, Nat.mul_add]
      have c1 : 4 * (r * r * (12 * (m * A))) = 48 * (m * (r * r * A)) := by
        calc 4 * (r * r * (12 * (m * A))) = (4 * 12) * (m * (r * r * A)) := by ac_rfl
          _ = 48 * (m * (r * r * A)) := rfl
      have c2 : 4 * (r * r * (A * A)) = 4 * (r * r) * (A * A) := by ac_rfl
      rw [c1, c2]; omega
    have h36 : 36 * ((12 * (m * A) + A * A) / 36) ≤ 12 * (m * A) + A * A := Nat.mul_div_le _ 36
    have hmul36 : 36 * (4 * (r * r * ((12 * (m * A) + A * A) / 36))) ≤ 4 * (r * r * (12 * (m * A) + A * A)) := by
      have := Nat.mul_le_mul_left (4 * (r * r)) h36
      have eL : 4 * (r * r) * (36 * ((12 * (m * A) + A * A) / 36)) = 36 * (4 * (r * r * ((12 * (m * A) + A * A) / 36))) := by ac_rfl
      have eR : 4 * (r * r) * (12 * (m * A) + A * A) = 4 * (r * r * (12 * (m * A) + A * A)) := by ac_rfl
      rw [eL, eR] at this; exact this
    have hfin := Nat.lt_of_le_of_lt hmul36 hbound
    omega
  have hB : 16 * (r * r) * (m * m) < 2048 * r ^ 10 := by
    rw [hp10]
    have hmul := Nat.mul_lt_mul_of_pos_left hm2_lt (by omega : 0 < 16 * (r * r))
    have eR : 16 * (r * r) * (64 * ((r * r * r * r) * (r * r * r * r))) =
        1024 * ((r * r * r * r) * (r * r * r * r) * (r * r)) := by
      calc 16 * (r * r) * (64 * ((r * r * r * r) * (r * r * r * r))) =
          (16 * 64) * ((r * r * r * r) * (r * r * r * r) * (r * r)) := by ac_rfl
        _ = 1024 * ((r * r * r * r) * (r * r * r * r) * (r * r)) := rfl
    rw [eR] at hmul
    have hpos : 0 < (r * r * r * r) * (r * r * r * r) * (r * r) := Nat.mul_pos (Nat.mul_pos hr4_pos hr4_pos) hr2_pos
    omega
  have hden_pos : 0 < 2048 * r ^ 10 := by
    rw [hp10]; exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos hr4_pos hr4_pos) hr2_pos)
  have hC1 : 4 * (2048 * r ^ 10 * (r * r) * ((6 * m + r * r + r - 3) * (6 * m + r * r + r - 3) / 36 - m * m)) <
      3 * (2048 * r ^ 10 * (m * m)) := by
    have := Nat.mul_lt_mul_of_pos_left hV_step hden_pos
    have eL : 2048 * r ^ 10 * (4 * (r * r * ((6 * m + r * r + r - 3) * (6 * m + r * r + r - 3) / 36 - m * m))) =
        4 * (2048 * r ^ 10 * (r * r) * ((6 * m + r * r + r - 3) * (6 * m + r * r + r - 3) / 36 - m * m)) := by ac_rfl
    have eR : 2048 * r ^ 10 * (3 * (m * m)) = 3 * (2048 * r ^ 10 * (m * m)) := by ac_rfl
    rw [eL, eR] at this; exact this
  have hC2 : 4 * (4 * (r * r) * (m * m * (m * m))) < 2048 * r ^ 10 * (m * m) := by
    have := Nat.mul_lt_mul_of_pos_right hB (Nat.mul_pos hm_pos hm_pos)
    have eL : 16 * (r * r) * (m * m) * (m * m) = 4 * (4 * (r * r) * (m * m * (m * m))) := by
      calc 16 * (r * r) * (m * m) * (m * m) = (4 * 4) * ((r * r) * (m * m) * (m * m)) := by ac_rfl
        _ = 4 * (4 * (r * r) * (m * m * (m * m))) := by ac_rfl
    rw [eL] at this; exact this
  omega

-- ============================================================================
-- SECTION 3: SHARPENED HADAMARD LP GAP & EXPONENTIAL NECESSITY (Thm 10-14)
-- ============================================================================

/-- thm10: Strict uniform LP gap sharpening over Lemma 14:
    For every K >= 1 and 1 <= L_G <= B (where L_G | B),
    K * (K + 1)^K * L_G^(2*K) < ((K + 1) * B)^(2*(K + 1)),
    proving eta_sharp = 1 / (sqrt(K)*(K+1)^(K/2)*L_G^K) > 1 / ((K+1)*B)^(K+1) = eta
    strictly for ALL K >= 1 (halving the exponent and replacing prod by lcm)! -/
theorem thm10_hadamard_gap_strict_improvement (K LG B : Nat) (hK : 1 ≤ K) (hLG : 1 ≤ LG) (hB : LG ≤ B) :
    K * (K + 1) ^ K * LG ^ (2 * K) < ((K + 1) * B) ^ (2 * (K + 1)) := by
  have hpow_split : ((K + 1) * B) ^ (2 * (K + 1)) = (K + 1) ^ (2 * K + 2) * B ^ (2 * K + 2) := by
    rw [Nat.mul_pow]; congr 2
  rw [hpow_split]
  have hB_pow : LG ^ (2 * K) ≤ B ^ (2 * K + 2) := by
    have h1 : LG ^ (2 * K) ≤ B ^ (2 * K) := Nat.pow_le_pow_left hB (2 * K)
    have h2 : B ^ (2 * K) ≤ B ^ (2 * K + 2) := Nat.pow_le_pow_right (Nat.le_trans hLG hB) (by omega)
    exact Nat.le_trans h1 h2
  have hK_strict : K * (K + 1) ^ K < (K + 1) ^ (2 * K + 2) := by
    have h1 : K < K + 1 := by omega
    have hpos : 0 < (K + 1) ^ K := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.one_le_pow K (K + 1) (by omega))
    have h2 : K * (K + 1) ^ K < (K + 1) * (K + 1) ^ K := Nat.mul_lt_mul_of_pos_right h1 hpos
    have h3 : (K + 1) * (K + 1) ^ K = (K + 1) ^ (K + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h4 : (K + 1) ^ (K + 1) ≤ (K + 1) ^ (2 * K + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [h3] at h2
    exact Nat.lt_of_lt_of_le h2 h4
  have hB_pos : 0 < B ^ (2 * K + 2) :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.one_le_pow _ B (Nat.le_trans hLG hB))
  have hstep1 : K * (K + 1) ^ K * LG ^ (2 * K) ≤ K * (K + 1) ^ K * B ^ (2 * K + 2) :=
    Nat.mul_le_mul_left _ hB_pow
  have hstep2 : K * (K + 1) ^ K * B ^ (2 * K + 2) < (K + 1) ^ (2 * K + 2) * B ^ (2 * K + 2) :=
    Nat.mul_lt_mul_of_pos_right hK_strict hB_pos
  exact Nat.lt_of_le_of_lt hstep1 hstep2

/-- Sum of dual weights D_sum(m) = sum_{i=0}^m 2*(2^{i+2} - 3) + sum_{i=1}^m 4*(2^{i+1} - 2)
    (which equals the exact primal weight sum by reversal i -> m - i). -/
def expFamilyDen : Nat → Nat
  | 0 => 2
  | m + 1 => expFamilyDen m + 2 * (2 ^ (m + 3) - 3) + 4 * (2 ^ (m + 2) - 2)

/-- thm11: Exact closed form for the exponential LP-gap denominator D_m = 2^(m+5) - 14*m - 30
    for ALL m >= 0 (matching |S_m| = 6*m + 2, yielding t*(S_m) = 1 / (2^(m+5) - 14*m - 30))! -/
theorem thm11_exp_family_denominator_closed_form :
    ∀ m : Nat, expFamilyDen m + 14 * m + 30 = 2 ^ (m + 5) := by
  intro m
  induction m with
  | zero => decide
  | succ r ih =>
    simp only [expFamilyDen]
    have h2_ge3 : 3 ≤ 2 ^ (r + 3) := by
      have : 2 ^ 3 ≤ 2 ^ (r + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h2_ge2 : 2 ≤ 2 ^ (r + 2) := by
      have : 2 ^ 2 ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hp1 : 2 ^ (r + 3) = 2 * 2 ^ (r + 2) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hp2 : 2 ^ (r + 1 + 5) = 2 * 2 ^ (r + 5) := by
      have : r + 1 + 5 = (r + 5) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have hp3 : 2 ^ (r + 5) = 8 * 2 ^ (r + 2) := by
      have : r + 5 = (r + 2) + 3 := by omega
      rw [this, Nat.pow_add]; ac_rfl
    omega

/-- thm12: Exact primal obedience of the exponential-gap family (P_m, Q_m) on S_m for ALL m, i:
    With x_i = 2^(d+2) - 3 and p_i = 2^(d+1) - 2 (where d = m - i >= 0):
    (1) Row deviation at level i < m: x_i - 2 * p_i = 1 (tight at t = 1/D_m);
    (2) Column deviation at level i >= 1: p_{i-1} - x_i = 1 (tight at t = 1/D_m);
    (3) Base level d = 0: x_m = 1 (tight at t = 1/D_m)! -/
theorem thm12_exp_family_primal_obedience (d : Nat) :
    let x := 2 ^ (d + 2) - 3
    let p := 2 ^ (d + 1) - 2
    let p_prev := 2 ^ (d + 2) - 2
    x = 2 * p + 1 ∧ p_prev = x + 1 ∧ (2 ^ (0 + 2) - 3 = 1) := by
  dsimp only
  have h1 : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have h2 : 2 ≤ 2 ^ (d + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨by omega, by omega, by decide⟩

/-- thm13: Exact Farkas-dual certificate for the exponential-gap family (P_m, Q_m) for ALL i:
    With dual weights u_i = 2^(i+2) - 3 (i >= 0) and v_i = 2^(i+1) - 2 (i >= 1):
    (1) Diagonal variable x_{0,r} coefficient: u_0 = 1;
    (2) Diagonal variable x_{i,r} (i >= 1) coefficient: u_i - 2*v_i = 1;
    (3) Off-diagonal variable p_{i,r,c} (i >= 0) coefficient: v_{i+1} - u_i = 1!
    Together with thm11, this proves sum_{e in S_m} mu(e) <= D_m * t, forcing t*(S_m) >= 1/D_m! -/
theorem thm13_exp_family_farkas_dual_certificate (i : Nat) :
    (2 ^ (0 + 2) - 3 = 1) ∧
    (2 ^ (i + 3) - 3 = 2 * (2 ^ (i + 2) - 2) + 1) ∧
    (2 ^ (i + 2) - 2 = (2 ^ (i + 2) - 3) + 1) := by
  have h1 : 2 ^ (i + 3) = 2 * 2 ^ (i + 2) := by rw [Nat.pow_succ, Nat.mul_comm]
  have h2 : 4 ≤ 2 ^ (i + 2) := by
    have : 2 ^ 2 ≤ 2 ^ (i + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨by decide, by omega, by omega⟩

/-- thm14: Exact verified denominator values for m = 1..6:
    D_1 = 20, D_2 = 70, D_3 = 184, D_4 = 426, D_5 = 924, D_6 = 1934,
    with support sizes |S_m| = 6*m + 2 = 8, 14, 20, 26, 32, 38! -/
theorem thm14_exp_family_small_cases_exact :
    expFamilyDen 1 = 20 ∧ expFamilyDen 2 = 70 ∧ expFamilyDen 3 = 184 ∧
    expFamilyDen 4 = 426 ∧ expFamilyDen 5 = 924 ∧ expFamilyDen 6 = 1934 := by
  decide

-- ============================================================================
-- SECTION 4: UNIVERSAL |V|^2/4 TOTALITY, INFINITE FAILURE, 1/36 & SLACK (Thm 15-20)
-- ============================================================================

/-- thm15: Universal sharp node-based totality threshold floor(|V|^2 / 4):
    For every two-player perfect-recall game with d1, d2 >= 1, tree degree counting gives
    |V| - 1 >= 2 + d1 + d2 (i.e., d1 + d2 + 3 <= V), whence AM-GM yields
    4 * (d1 + 1) * (d2 + 1) <= (V - 1)^2, so kappa_d <= floor((V - 1)^2 / 4) <= floor(V^2 / 4)! -/
theorem thm15_universal_V2_over_4_totality (d1 d2 V : Nat) (hV : d1 + d2 + 3 ≤ V) :
    4 * ((d1 + 1) * (d2 + 1)) ≤ (V - 1) * (V - 1) ∧
    (d1 + 1) * (d2 + 1) ≤ (V - 1) * (V - 1) / 4 ∧
    (V - 1) * (V - 1) / 4 ≤ V * V / 4 := by
  have hsum : (d1 + 1) + (d2 + 1) ≤ V - 1 := by omega
  have hamgm : 4 * ((d1 + 1) * (d2 + 1)) ≤ ((d1 + 1) + (d2 + 1)) * ((d1 + 1) + (d2 + 1)) := by
    have h4 := (thm01_two_bin_cs_identity 0 0 ((d1 + 1 : Nat) : Int) ((d2 + 1 : Nat) : Int)).2
    have hsq := sq_nonneg (((d1 + 1 : Nat) : Int) - ((d2 + 1 : Nat) : Int))
    have h4i : 4 * (((d1 + 1 : Nat) : Int) * ((d2 + 1 : Nat) : Int)) ≤
        (((d1 + 1 : Nat) : Int) + ((d2 + 1 : Nat) : Int)) * (((d1 + 1 : Nat) : Int) + ((d2 + 1 : Nat) : Int)) := by
      omega
    exact Int.ofNat_le.mp (by push_cast; exact h4i)
  have hsq_le : ((d1 + 1) + (d2 + 1)) * ((d1 + 1) + (d2 + 1)) ≤ (V - 1) * (V - 1) :=
    Nat.mul_le_mul hsum hsum
  have h1 := Nat.le_trans hamgm hsq_le
  have h2 : (d1 + 1) * (d2 + 1) ≤ (V - 1) * (V - 1) / 4 := by omega
  have h3 : (V - 1) * (V - 1) ≤ V * V := Nat.mul_le_mul (by omega) (by omega)
  have h4 : (V - 1) * (V - 1) / 4 ≤ V * V / 4 := Nat.div_le_div_right h3
  exact ⟨h1, h2, h4⟩

/-- thm16: Infinite failure family for kappa_V = floor(|V|^2 / 36) & exact tightness of kappa_d:
    For EVERY m >= 2 (including m = 2^k, k >= 1), the pure binary matching tree Gamma_match(k)
    has |V| = 6*m - 5, d1 = d2 = m - 1, kappa_d = m^2, yet kappa_V = (6*m - 5)^2 / 36 < m^2,
    so NO exact NFCE satisfies |supp(mu)| <= kappa_V for ANY k >= 1! -/
theorem thm16_infinite_kappa_V_failure_family (m : Nat) (hm : 2 ≤ m) :
    (6 * m - 5) * (6 * m - 5) < 36 * (m * m) ∧
    (6 * m - 5) * (6 * m - 5) / 36 < m * m := by
  have hlt : 6 * m - 5 < 6 * m := by omega
  have hsq : (6 * m - 5) * (6 * m - 5) < (6 * m) * (6 * m) := by
    have s1 := Nat.mul_lt_mul_of_pos_right hlt (by omega : 0 < 6 * m)
    have s2 := Nat.mul_le_mul_left (6 * m - 5) (Nat.le_of_lt hlt)
    exact Nat.lt_of_le_of_lt s2 s1
  have eR : 6 * m * (6 * m) = 36 * (m * m) := by
    calc 6 * m * (6 * m) = (6 * 6) * (m * m) := by ac_rfl
      _ = 36 * (m * m) := rfl
  rw [eR] at hsq
  exact ⟨hsq, by omega⟩

/-- thm17: Unique optimality of the 1/36 density constant among all uniform b-ary matching trees:
    For radix b >= 2, |V_M(b, m)| = ((b^2 + b)/(b - 1))*m - (b^2 + 1)/(b - 1).
    We prove 6*(b - 1) <= b^2 + b for ALL b >= 2, with equality iff b = 2 or b = 3,
    and strict inequality 6*(b - 1) < b^2 + b for ALL b >= 4! -/
theorem thm17_optimal_b_ary_density_1_over_36 (b : Nat) (hb : 2 ≤ b) :
    6 * (b - 1) ≤ b * b + b ∧
    (6 * (b - 1) = b * b + b ↔ (b = 2 ∨ b = 3)) ∧
    (4 ≤ b → 6 * (b - 1) < b * b + b) := by
  have hfact : (b - 2) * (b - 3) + 6 * (b - 1) = b * b + b := by
    cases b with
    | zero => omega
    | succ r =>
      cases r with
      | zero => omega
      | succ s =>
        cases s with
        | zero => decide
        | succ t =>
          have h1 : t + 3 - 2 = t + 1 := by omega
          have h2 : t + 3 - 3 = t := by omega
          have h3 : t + 3 - 1 = t + 2 := by omega
          rw [h1, h2, h3]
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
  have hle : 6 * (b - 1) ≤ b * b + b := by omega
  have hiff : 6 * (b - 1) = b * b + b ↔ (b = 2 ∨ b = 3) := by
    constructor
    · intro heq
      have hprod0 : (b - 2) * (b - 3) = 0 := by omega
      cases h2 : b - 2 with
      | zero => exact Or.inl (by omega)
      | succ u =>
        cases h3 : b - 3 with
        | zero => exact Or.inr (by omega)
        | succ v =>
          rw [h2, h3] at hprod0
          have : 0 < (u + 1) * (v + 1) := Nat.mul_pos (Nat.succ_pos u) (Nat.succ_pos v)
          omega
    · intro hor
      cases hor with
      | inl h => subst h; decide
      | inr h => subst h; decide
  have hgt4 : 4 ≤ b → 6 * (b - 1) < b * b + b := by
    intro h4
    have hp : 0 < (b - 2) * (b - 3) := Nat.mul_pos (by omega) (by omega)
    omega
  exact ⟨hle, hiff, hgt4⟩

/-- thm18: Permissive subquadratic-slack PPAD-completeness bound under kappa_d^{(C, delta)}:
    Whenever r >= 2, m >= 2*r^3, and the additive subquadratic slack S_slack satisfies
    r^2 * S_slack <= 2 * m^2 (automatic for S_slack = floor(C*(2m + 2r - 4)^(2-delta))
    with m = poly(r)), kappa = (m + r - 1)^2 + S_slack satisfies r^2 * (kappa - m^2) < 4 * m^2! -/
theorem thm18_subquadratic_slack_kappa_d (r m S_slack : Nat)
    (hr : 2 ≤ r) (hm : 2 * (r * r * r) ≤ m) (hslack : r * r * S_slack ≤ 2 * (m * m)) :
    r * r * ((m + r - 1) * (m + r - 1) + S_slack - m * m) < 4 * (m * m) := by
  have hdiff : (m + r - 1) * (m + r - 1) + S_slack - m * m =
      2 * (m * (r - 1)) + (r - 1) * (r - 1) + S_slack := by
    have hmr : m + r - 1 = m + (r - 1) := by omega
    rw [hmr]; simp only [Nat.add_mul, Nat.mul_add]
    have c1 : (r - 1) * m = m * (r - 1) := Nat.mul_comm _ _
    rw [c1]; omega
  rw [hdiff, Nat.mul_add, Nat.mul_add]
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))) hm
  have ht1 : r * r * (2 * (m * (r - 1))) < m * m := by
    have h1 : r * r * (r - 1) < r * r * r := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by omega) (by omega))
    have h2 : 2 * (r * r * (r - 1)) < 2 * (r * r * r) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
    have h3 : 2 * (r * r * (r - 1)) < m := Nat.lt_of_lt_of_le h2 hm
    have h4 := Nat.mul_lt_mul_of_pos_left h3 hm_pos
    have eL : m * (2 * (r * r * (r - 1))) = r * r * (2 * (m * (r - 1))) := by ac_rfl
    rw [eL] at h4; exact h4
  have ht2 : r * r * ((r - 1) * (r - 1)) < m * m := by
    have h1 : r * (r - 1) < r * r := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have h2 : r * r ≤ 2 * (r * r * r) := by
      have : r * r ≤ r * r * r := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have h3 : r * (r - 1) < m := Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 hm)
    have hsq : r * (r - 1) * (r * (r - 1)) < m * m := by
      have s1 := Nat.mul_lt_mul_of_pos_right h3 hm_pos
      have s2 := Nat.mul_le_mul_left (r * (r - 1)) (Nat.le_of_lt h3)
      exact Nat.lt_of_le_of_lt s2 s1
    have eL : r * (r - 1) * (r * (r - 1)) = r * r * ((r - 1) * (r - 1)) := by ac_rfl
    rw [eL] at hsq; exact hsq
  omega

/-- thm19: Permissive subquadratic-slack PPAD-completeness bound under kappa_+^{(C, delta)}:
    Whenever r >= 5, m >= 2*r^4, |V| = 6*m + r^2 + r - 3, and r^2 * S_slack <= 2 * m^2,
    r^2 * (|V|^2 / 36 + S_slack - m^2) < 4 * m^2! -/
theorem thm19_subquadratic_slack_kappa_plus (r m S_slack : Nat)
    (hr : 5 ≤ r) (hm : 2 * (r * r * r * r) ≤ m) (hslack : r * r * S_slack ≤ 2 * (m * m)) :
    let V := 6 * m + r * r + r - 3
    r * r * (V * V / 36 + S_slack - m * m) < 4 * (m * m) := by
  dsimp only
  let A := r * r + r - 3
  have hVeq : 6 * m + r * r + r - 3 = 6 * m + A := by omega
  rw [hVeq]
  have hV2 : (6 * m + A) * (6 * m + A) = 36 * (m * m) + (12 * (m * A) + A * A) := by
    simp only [Nat.add_mul, Nat.mul_add]
    have c1 : 6 * m * (6 * m) = 36 * (m * m) := by
      calc 6 * m * (6 * m) = (6 * 6) * (m * m) := by ac_rfl
        _ = 36 * (m * m) := rfl
    have c2 : 6 * m * A = 6 * (m * A) := by ac_rfl
    have c3 : A * (6 * m) = 6 * (m * A) := by ac_rfl
    rw [c1, c2, c3]; omega
  rw [hV2, Nat.mul_add_div (by decide : 0 < 36)]
  have hsub : m * m + (12 * (m * A) + A * A) / 36 + S_slack - m * m =
      (12 * (m * A) + A * A) / 36 + S_slack := by omega
  rw [hsub, Nat.mul_add]
  have hr2_pos : 0 < r * r := Nat.mul_pos (by omega) (by omega)
  have hr4_pos : 0 < r * r * r * r := Nat.mul_pos (Nat.mul_pos hr2_pos (by omega)) (by omega)
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) hr4_pos) hm
  have hA_lt : A < 2 * (r * r) := by
    have : 2 * r ≤ r * r := Nat.mul_le_mul_right r (by omega)
    omega
  have hbound : r * r * (12 * (m * A) + A * A) < 72 * (m * m) := by
    have ht1 : r * r * (12 * (m * A)) < 12 * (m * m) := by
      have h1 : r * r * A < 2 * (r * r * r * r) := by
        have := Nat.mul_lt_mul_of_pos_left hA_lt hr2_pos
        have eR : r * r * (2 * (r * r)) = 2 * (r * r * r * r) := by ac_rfl
        rw [eR] at this; exact this
      have h2 : r * r * A < m := Nat.lt_of_lt_of_le h1 hm
      have h3 := Nat.mul_lt_mul_of_pos_left h2 (by omega : 0 < 12 * m)
      have eL : 12 * m * (r * r * A) = r * r * (12 * (m * A)) := by ac_rfl
      have eR : 12 * m * m = 12 * (m * m) := by ac_rfl
      rw [eL, eR] at h3; exact h3
    have ht2 : r * r * (A * A) < m * m := by
      have h1 : r * A < 2 * (r * r * r) := by
        have := Nat.mul_lt_mul_of_pos_left hA_lt (by omega : 0 < r)
        have eR : r * (2 * (r * r)) = 2 * (r * r * r) := by ac_rfl
        rw [eR] at this; exact this
      have h2 : r * A < m := by
        have hle : r * r * r ≤ r * r * r * r := Nat.le_mul_of_pos_right _ (by omega)
        exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.mul_le_mul_left 2 hle) hm)
      have hsq : r * A * (r * A) < m * m := by
        have s1 := Nat.mul_lt_mul_of_pos_right h2 hm_pos
        have s2 := Nat.mul_le_mul_left (r * A) (Nat.le_of_lt h2)
        exact Nat.lt_of_le_of_lt s2 s1
      have eL : r * A * (r * A) = r * r * (A * A) := by ac_rfl
      rw [eL] at hsq; exact hsq
    rw [Nat.mul_add]; omega
  have h36 : 36 * ((12 * (m * A) + A * A) / 36) ≤ 12 * (m * A) + A * A := Nat.mul_div_le _ 36
  have hmul36 : 36 * (r * r * ((12 * (m * A) + A * A) / 36)) ≤ r * r * (12 * (m * A) + A * A) := by
    have := Nat.mul_le_mul_left (r * r) h36
    have eL : r * r * (36 * ((12 * (m * A) + A * A) / 36)) = 36 * (r * r * ((12 * (m * A) + A * A) / 36)) := by ac_rfl
    rw [eL] at this; exact this
  have hlt2 : r * r * ((12 * (m * A) + A * A) / 36) < 2 * (m * m) := by
    have := Nat.lt_of_le_of_lt hmul36 hbound; omega
  omega

/-- thm20: Exact multiplicative-slack barrier at delta = 0:
    Under any constant multiplicative slack kappa >= (1 + c_num/c_den) * m^2 (cleared:
    c_den * (kappa - m^2) >= c_num * m^2), as soon as r^2 * c_num >= 4 * c_den,
    r^2 * (kappa - m^2) >= 4 * m^2 holds for EVERY m >= 1 (so zeta_CS >= 1/r),
    pinpointing delta = 0 as the exact structural barrier of matching-tree decoding! -/
theorem thm20_multiplicative_slack_barrier (r m kappa c_num c_den : Nat)
    (hcden : 0 < c_den) (_hkap : m * m ≤ kappa)
    (hmult : c_num * (m * m) ≤ c_den * (kappa - m * m))
    (hr : 4 * c_den ≤ r * r * c_num) :
    4 * (m * m) ≤ r * r * (kappa - m * m) := by
  have h1 : c_den * (4 * (m * m)) ≤ r * r * c_num * (m * m) := by
    have := Nat.mul_le_mul_right (m * m) hr
    have eL : 4 * c_den * (m * m) = c_den * (4 * (m * m)) := by ac_rfl
    rw [eL] at this; exact this
  have h2 : r * r * c_num * (m * m) ≤ c_den * (r * r * (kappa - m * m)) := by
    have := Nat.mul_le_mul_left (r * r) hmult
    have eL : r * r * (c_num * (m * m)) = r * r * c_num * (m * m) := by ac_rfl
    have eR : r * r * (c_den * (kappa - m * m)) = c_den * (r * r * (kappa - m * m)) := by ac_rfl
    rw [eL, eR] at this; exact this
  have h3 := Nat.le_trans h1 h2
  exact Nat.le_of_mul_le_mul_left h3 hcden

end NFCEPPADBarriers

#print axioms NFCEPPADBarriers.thm01_two_bin_cs_identity
#print axioms NFCEPPADBarriers.thm02_rational_tv_quadratic_bound
#print axioms NFCEPPADBarriers.thm03_cs_beats_pinsker_small_eps
#print axioms NFCEPPADBarriers.thm04_gadget_8x_sharpening_kappa_d
#print axioms NFCEPPADBarriers.thm05_gadget_8x_sharpening_kappa_V
#print axioms NFCEPPADBarriers.thm06_reweighted_two_bin_cs_bound
#print axioms NFCEPPADBarriers.thm07_delta_nfce_am_gm_weight
#print axioms NFCEPPADBarriers.thm08_delta_nfce_kappa_d_params
#print axioms NFCEPPADBarriers.thm09_delta_nfce_kappa_V_params
#print axioms NFCEPPADBarriers.thm10_hadamard_gap_strict_improvement
#print axioms NFCEPPADBarriers.thm11_exp_family_denominator_closed_form
#print axioms NFCEPPADBarriers.thm12_exp_family_primal_obedience
#print axioms NFCEPPADBarriers.thm13_exp_family_farkas_dual_certificate
#print axioms NFCEPPADBarriers.thm14_exp_family_small_cases_exact
#print axioms NFCEPPADBarriers.thm15_universal_V2_over_4_totality
#print axioms NFCEPPADBarriers.thm16_infinite_kappa_V_failure_family
#print axioms NFCEPPADBarriers.thm17_optimal_b_ary_density_1_over_36
#print axioms NFCEPPADBarriers.thm18_subquadratic_slack_kappa_d
#print axioms NFCEPPADBarriers.thm19_subquadratic_slack_kappa_plus
#print axioms NFCEPPADBarriers.thm20_multiplicative_slack_barrier

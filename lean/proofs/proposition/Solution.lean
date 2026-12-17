import Target
import Mathlib

/-!
# Bouras's continued-fraction denominators (OEIS A372763) are 1 or prime

Proof sketch.
* Forward Möbius product: the fold equals ((L+1)s - (L+2)L) / (R(L+1)s - (L+2)R(L)),
  where R 1 = 0, R 2 = 1, R (j+3) = (j+3) (R (j+2) - R (j+1)).
* Hence for n = i + 3, 1 / tail = N / m with m = 6n - 5 and an explicit integer N.
* A Wronskian identity gives 2 (n-1) N = 2 m R(n-1) + n!.
* So for every prime p ≤ n dividing m, the full power p ^ v_p(m) divides n!, hence
  divides N, and p cannot divide the reduced denominator. Every prime factor of the
  reduced denominator therefore exceeds n. Since m < (n+1)^2, the denominator is 1 or prime.
* Small cases 3 ≤ n ≤ 23 are checked by kernel computation.
-/

namespace Bouras62C6

def Rp : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | j + 1 => ((Rp j).2, ((j : ℤ) + 3) * ((Rp j).2 - (Rp j).1))

def R : ℕ → ℤ
  | 0 => 0
  | j + 1 => (Rp j).1

theorem R_one : R 1 = 0 := rfl
theorem R_two : R 2 = 1 := rfl
theorem R_rec (j : ℕ) : R (j + 3) = ((j : ℤ) + 3) * (R (j + 2) - R (j + 1)) := rfl

theorem wronskian (i : ℕ) :
    2 * (((i : ℤ) + 1) * R (i + 2) - ((i : ℤ) + 2) * R (i + 1)) = ((i + 2).factorial : ℤ) := by
  induction i with
  | zero => simp [R_one, R_two, Nat.factorial]
  | succ i ih =>
    have hf : (i + 3).factorial = (i + 3) * (i + 2).factorial := Nat.factorial_succ (i + 2)
    rw [show i + 1 + 2 = i + 3 by ring, show i + 1 + 1 = i + 2 by ring, R_rec, hf]
    push_cast
    linear_combination ((i : ℤ) + 3) * ih

def f : ℕ → ℚ → ℚ := fun (k : ℕ) (t : ℚ) => (k : ℚ) - ((k : ℚ) + 1) / t

theorem fold_formula (i : ℕ) : ∀ s : ℚ, (i : ℚ) + 1 ≤ s →
    (List.range' 2 (i + 1)).foldr f s =
      (((i : ℚ) + 2) * s - ((i : ℚ) + 3) * ((i : ℚ) + 1)) /
        ((R (i + 2) : ℚ) * s - ((i : ℚ) + 3) * (R (i + 1) : ℚ)) := by
  induction i with
  | zero =>
    intro s hs
    have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
    simp [List.range', f, R_one, R_two]
    field_simp
    ring
  | succ i ih =>
    intro s hs
    push_cast at hs
    have hpos : (0 : ℚ) < s := by
      have : (0 : ℚ) ≤ (i : ℚ) := Nat.cast_nonneg i
      linarith
    have hs0 : s ≠ 0 := hpos.ne'
    rw [List.range'_concat, List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil]
    have hs'v : f (2 + 1 * (i + 1)) s = ((i : ℚ) + 3) - ((i : ℚ) + 4) / s := by
      simp only [f]; push_cast; ring
    have hge : (i : ℚ) + 1 ≤ f (2 + 1 * (i + 1)) s := by
      rw [hs'v]
      have : ((i : ℚ) + 4) / s ≤ 2 := by
        rw [div_le_iff₀ hpos]; linarith
      linarith
    rw [ih _ hge, hs'v]
    have hn : ((i : ℚ) + 2) * (((i : ℚ) + 3) - ((i : ℚ) + 4) / s) - ((i : ℚ) + 3) * ((i : ℚ) + 1)
        = (((i : ℚ) + 3) * s - ((i : ℚ) + 4) * ((i : ℚ) + 2)) / s := by
      field_simp; ring
    have hd : (R (i + 2) : ℚ) * (((i : ℚ) + 3) - ((i : ℚ) + 4) / s) - ((i : ℚ) + 3) * (R (i + 1) : ℚ)
        = ((((i : ℚ) + 3) * ((R (i + 2) : ℚ) - R (i + 1))) * s - ((i : ℚ) + 4) * R (i + 2)) / s := by
      field_simp; ring
    rw [hn, hd, div_div_div_cancel_right₀ hs0]
    rw [show i + 1 + 2 = i + 3 by ring, show i + 1 + 1 = i + 2 by ring, R_rec]
    push_cast
    ring_nf

def N (i : ℕ) : ℤ := R (i + 2) * ((i : ℤ) + 8) - ((i : ℤ) + 3) * R (i + 1)

theorem inv_tail (i : ℕ) :
    (1 : ℚ) / (List.range' 2 (i + 3 - 2)).foldr
        (fun (k : ℕ) (t : ℚ) => (k : ℚ) - ((k : ℚ) + 1) / t) (((i + 3 : ℕ) : ℚ) + 5)
      = (N i : ℚ) / ((6 * i + 13 : ℕ) : ℚ) := by
  have h := fold_formula i (((i + 3 : ℕ) : ℚ) + 5) (by push_cast; linarith)
  rw [show i + 3 - 2 = i + 1 by omega]
  change (1 : ℚ) / (List.range' 2 (i + 1)).foldr f (((i + 3 : ℕ) : ℚ) + 5) = _
  rw [h, one_div_div]
  unfold N
  push_cast
  congr 1 <;> ring

theorem key (i : ℕ) :
    2 * ((i : ℤ) + 2) * N i = 2 * ((6 * i + 13 : ℕ) : ℤ) * R (i + 2) + ((i + 3).factorial : ℤ) := by
  have hw := wronskian i
  have hf : (i + 3).factorial = (i + 3) * (i + 2).factorial := Nat.factorial_succ (i + 2)
  rw [hf]
  unfold N
  push_cast
  linear_combination ((i : ℤ) + 3) * hw

theorem den_facts (M : ℤ) (m : ℕ) (hm : 0 < m) :
    ∃ c : ℕ, m = ((M : ℚ) / (m : ℚ)).den * c ∧
      M.natAbs = ((M : ℚ) / (m : ℚ)).num.natAbs * c := by
  set q : ℚ := (M : ℚ) / (m : ℚ) with hqdef
  have hq : (q.num : ℚ) / q.den = q := Rat.num_div_den q
  have hden : (q.den : ℚ) ≠ 0 := by positivity
  have hm' : (m : ℚ) ≠ 0 := by positivity
  have h1 : q.num * (m : ℤ) = M * (q.den : ℤ) := by
    have h0 : (q.num : ℚ) / q.den = (M : ℚ) / m := hq
    rw [div_eq_div_iff hden hm'] at h0
    exact_mod_cast h0
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have h2 : q.den ∣ q.num.natAbs * m := by
    have := congrArg Int.natAbs h1
    rw [Int.natAbs_mul, Int.natAbs_mul] at this
    simp only [Int.natAbs_natCast] at this
    exact ⟨M.natAbs, by rw [this]; ring⟩
  have h3 : q.den ∣ m := (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left h2
  obtain ⟨c, hc⟩ := h3
  refine ⟨c, hc, ?_⟩
  have hdpos : (q.den : ℤ) ≠ 0 := by positivity
  rw [hc] at h1
  push_cast at h1
  have h4 : q.num * (c : ℤ) = M := by
    apply mul_right_cancel₀ hdpos
    linear_combination h1
  rw [← h4, Int.natAbs_mul]
  simp

theorem pow_dvd_fact (p : ℕ) (hp : 0 < p) : ∀ k, p ^ k ∣ (k * p).factorial
  | 0 => by simp
  | k + 1 => by
    have ih := pow_dvd_fact p hp k
    rw [pow_succ, show (k + 1) * p = k * p + p by ring]
    exact (mul_dvd_mul ih (Nat.dvd_factorial hp le_rfl)).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem six_le_five_pow (j : ℕ) : 6 * (j + 3) ≤ 5 ^ (j + 2) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [show j + 1 + 2 = (j + 2) + 1 by ring, pow_succ]
    omega

theorem kp_le (i p k : ℕ) (hi : 21 ≤ i) (hp5 : 5 ≤ p) (hk : 1 ≤ k)
    (hpk : p ^ k ≤ 6 * i + 13) (hpn : p ≤ i + 3) : k * p ≤ i + 3 := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with h | h | h
  · subst h; omega
  · subst h
    by_contra hc
    have hc' : i + 3 < 2 * p := Nat.lt_of_not_le hc
    nlinarith
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have h1 : 5 ^ (j + 2) * p ≤ p ^ (j + 3) := by
      rw [pow_succ p (j + 2)]
      exact Nat.mul_le_mul_right p (Nat.pow_le_pow_left hp5 _)
    have h2 := six_le_five_pow j
    have h3 : 6 * (j + 3) * p ≤ 5 ^ (j + 2) * p := Nat.mul_le_mul_right p h2
    nlinarith

theorem large (i : ℕ) (hi : 21 ≤ i) :
    (((N i : ℚ) / ((6 * i + 13 : ℕ) : ℚ)).den = 1 ∨
      Nat.Prime ((N i : ℚ) / ((6 * i + 13 : ℕ) : ℚ)).den) := by
  set m := 6 * i + 13 with hm
  set q : ℚ := (N i : ℚ) / (m : ℚ) with hq
  obtain ⟨c, hc, hN⟩ := den_facts (N i) m (by omega)
  rw [← hq] at hc hN
  have big : ∀ p, p.Prime → p ∣ q.den → i + 3 < p := by
    intro p hp hpd
    by_contra hle'
    have hle : p ≤ i + 3 := Nat.le_of_not_lt hle'
    have hpm : p ∣ m := hc ▸ Dvd.dvd.mul_right hpd c
    have hp5 : 5 ≤ p := by
      have h2 := hp.two_le
      rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p) with h | h | h | h
      · subst h; omega
      · subst h; omega
      · subst h; omega
      · exact h
    set k := m.factorization p with hkdef
    have hk1 : 1 ≤ k := hp.factorization_pos_of_dvd (by omega) hpm
    have hpkm : p ^ k ∣ m := Nat.ordProj_dvd m p
    have hpkle : p ^ k ≤ m := Nat.le_of_dvd (by omega) hpkm
    have hkp : k * p ≤ i + 3 := kp_le i p k hi hp5 hk1 hpkle hle
    have hfact : p ^ k ∣ (i + 3).factorial :=
      (pow_dvd_fact p hp.pos k).trans (Nat.factorial_dvd_factorial hkp)
    have hZ : ((p ^ k : ℕ) : ℤ) ∣ 2 * ((i : ℤ) + 2) * N i := by
      rw [key i]
      exact dvd_add (Dvd.dvd.mul_right (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpkm) 2) _)
        (Int.natCast_dvd_natCast.mpr hfact)
    have hcop : Nat.Coprime (p ^ k) (2 * (i + 2)) := by
      apply Nat.Coprime.pow_left
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro h
      have h' : p ∣ m - 3 * (2 * (i + 2)) := Nat.dvd_sub hpm (dvd_mul_of_dvd_right h 3)
      rw [show m - 3 * (2 * (i + 2)) = 1 by omega] at h'
      exact hp.one_lt.ne' (Nat.dvd_one.mp h')
    have hNat : p ^ k ∣ (N i).natAbs := by
      have h0 := Int.natAbs_dvd_natAbs.mpr hZ
      rw [Int.natAbs_mul, Int.natAbs_mul] at h0
      have e1 : ((2 : ℤ)).natAbs = 2 := rfl
      have e2 : ((i : ℤ) + 2).natAbs = i + 2 := by omega
      rw [e1, e2, Int.natAbs_natCast] at h0
      exact hcop.dvd_of_dvd_mul_left h0
    rw [hN] at hNat
    have hcop2 : Nat.Coprime (p ^ k) q.num.natAbs := by
      apply Nat.Coprime.pow_left
      exact Nat.Coprime.coprime_dvd_left hpd q.reduced.symm
    have hpc : p ^ k ∣ c := hcop2.dvd_of_dvd_mul_left hNat
    have hsucc : p ^ (k + 1) ∣ m := by
      rw [hc, pow_succ, mul_comm (p ^ k) p]
      exact mul_dvd_mul hpd hpc
    exact Nat.pow_succ_factorization_not_dvd (by omega) hp hsucc
  by_cases h1 : q.den = 1
  · left; exact h1
  right
  by_contra hnp
  have hdpos : 0 < q.den := q.den_pos
  have hmin := Nat.minFac_prime h1
  have hsq := Nat.minFac_sq_le_self hdpos hnp
  have hbig := big _ hmin (Nat.minFac_dvd q.den)
  have hdm : q.den ≤ m := Nat.le_of_dvd (by omega) ⟨c, hc⟩
  nlinarith

theorem aux (q : ℚ) (v : ℕ) (h : q.den = v) (hv : v = 1 ∨ Nat.Prime v) :
    q.den = 1 ∨ Nat.Prime q.den := h ▸ hv

end Bouras62C6

open Bouras62C6 in
theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  dsimp only
  by_cases hsmall : n ≤ 23
  · interval_cases n
    · exact aux _ 13 (by decide +kernel) (by norm_num)
    · exact aux _ 19 (by decide +kernel) (by norm_num)
    · exact aux _ 5 (by decide +kernel) (by norm_num)
    · exact aux _ 31 (by decide +kernel) (by norm_num)
    · exact aux _ 37 (by decide +kernel) (by norm_num)
    · exact aux _ 43 (by decide +kernel) (by norm_num)
    · exact aux _ 7 (by decide +kernel) (by norm_num)
    · exact aux _ 11 (by decide +kernel) (by norm_num)
    · exact aux _ 61 (by decide +kernel) (by norm_num)
    · exact aux _ 67 (by decide +kernel) (by norm_num)
    · exact aux _ 73 (by decide +kernel) (by norm_num)
    · exact aux _ 79 (by decide +kernel) (by norm_num)
    · exact aux _ 17 (by decide +kernel) (by norm_num)
    · exact aux _ 1 (by decide +kernel) (by norm_num)
    · exact aux _ 97 (by decide +kernel) (by norm_num)
    · exact aux _ 103 (by decide +kernel) (by norm_num)
    · exact aux _ 109 (by decide +kernel) (by norm_num)
    · exact aux _ 23 (by decide +kernel) (by norm_num)
    · exact aux _ 11 (by decide +kernel) (by norm_num)
    · exact aux _ 127 (by decide +kernel) (by norm_num)
    · exact aux _ 1 (by decide +kernel) (by norm_num)
  · obtain ⟨i, rfl⟩ : ∃ i, n = i + 3 := ⟨n - 3, by omega⟩
    rw [inv_tail i]
    exact large i (by omega)

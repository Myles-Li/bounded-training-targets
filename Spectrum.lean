import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic

noncomputable section
namespace Spectrum
set_option maxHeartbeats 1500000
def e : ℕ → ℕ → ℕ → ℝ
 | 0, _, _ => 1
 | k+1, a, d => ((a:ℝ)^2 * e k (a-1) d - (d:ℝ)^2 * e k a (d-1)) / ((a:ℝ)+d)^2

theorem leftEnd (k a : ℕ) (ha : k ≤ a) : e k a 0 = 1 := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    have h : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    rw [e, ih (a-1) (by omega)]
    simp only [Nat.cast_zero, add_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero, mul_one]
    field_simp

theorem rightEnd (k d : ℕ) (hd : k ≤ d) : e k 0 d = 1 ∨ e k 0 d = -1 := by
  induction k generalizing d with
  | zero => exact Or.inl rfl
  | succ k ih =>
    have h : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    rw [e]
    simp only [Nat.cast_zero, zero_add, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_sub]
    rcases ih (d-1) (by omega) with t|t
    · right; rw [t]; field_simp
    · left; rw [t]; field_simp

def N (a d : ℝ) := (a+d-1)*(a-d)^2 + 2*a*d
def den (a d : ℝ) := (a+d)^2*(a+d-1)
def ok (a d x : ℝ) := -N a d ≤ den a d*x ∧ den a d*x ≤ N a d

theorem one (a d : ℕ) (h : 1 ≤ a+d) : e 1 a d = ((a:ℝ)-d)/(a+d) := by
  have h' : (0:ℝ) < (a:ℝ)+d := by exact_mod_cast h
  simp only [e]
  field_simp
  ring

theorem start (a d : ℕ) (h : 2 ≤ a+d) : ok a d (e 2 a d) := by
  have hp : (2:ℝ) ≤ (a:ℝ)+d := by exact_mod_cast h
  have eq : den a d * e 2 a d = ((a:ℝ)+d-1)*(a-d:ℝ)^2-2*a*d := by
    rw [e]
    have h1 : (0:ℝ) < (a:ℝ)+d-1 := by linarith
    have h2 : (0:ℝ) < (a:ℝ)+d := by linarith
    rw [one _ _ (by omega), one _ _ (by omega)]
    unfold den
    cases a with
    | zero =>
      have hd : 1 ≤ d := by omega
      rw [Nat.cast_sub hd]
      simp only [Nat.cast_zero, Nat.cast_one, zero_add, zero_pow (by decide : 2 ≠ 0), zero_mul]
      simp only [Nat.cast_zero, zero_add] at h1 h2
      field_simp
      ring
    | succ a =>
      cases d with
      | zero =>
        simp only [Nat.succ_sub_one, Nat.cast_zero, Nat.cast_succ, add_zero] at *
        have : (0:ℝ) < a := by linarith
        field_simp
        ring
      | succ d =>
        simp only [Nat.succ_sub_one, Nat.cast_succ] at *
        have e1 : (0:ℝ) < a+(d+1:ℝ) := by positivity
        have e2 : (0:ℝ) < (a+1:ℝ)+d := by positivity
        field_simp
        ring
  unfold ok N
  rw [eq]
  have hu := mul_nonneg (show 0 ≤ (a:ℝ)+d-1 by linarith) (sq_nonneg ((a:ℝ)-d))
  constructor <;> nlinarith [show 0 ≤ (a:ℝ)*d by positivity]

theorem slack (a d : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) (h : 3 ≤ a+d) :
    (a:ℝ)^2 * N (a-1) d + (d:ℝ)^2 * N a (d-1) ≤ N a d * ((a:ℝ)+d-1)*((a:ℝ)+d-2) := by
  have fac : N a d * ((a:ℝ)+d-1)*((a:ℝ)+d-2) -
      ((a:ℝ)^2*N (a-1) d + (d:ℝ)^2*N a (d-1)) =
      (a:ℝ)*d*((2*((a:ℝ)+d)-5)*((a:ℝ)-d)^2 + ((a:ℝ)+d-2)*((a:ℝ)+d-4)) := by unfold N; ring
  apply sub_nonneg.mp
  rw [fac]
  apply mul_nonneg (by positivity)
  by_cases h4 : 4 ≤ a+d
  · have : (4:ℝ) ≤ (a:ℝ)+d := by exact_mod_cast h4
    exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (mul_nonneg (by linarith) (by linarith))
  have z : a=1 ∧ d=2 ∨ a=2 ∧ d=1 := by omega
  rcases z with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp only [Nat.cast_one, Nat.cast_ofNat] <;> norm_num

theorem step (a d : ℕ) (u v : ℝ) (ha : 1 ≤ a) (hd : 1 ≤ d) (h : 3 ≤ a+d)
    (hu : ok (a-1:ℝ) d u) (hv : ok a (d-1:ℝ) v) :
    ok a d (((a:ℝ)^2*u-(d:ℝ)^2*v)/((a:ℝ)+d)^2) := by
  have hm : (3:ℝ) ≤ (a:ℝ)+d := by exact_mod_cast h
  have hp : (0:ℝ) < (a:ℝ)+d := by linarith
  have B := slack a d ha hd h
  have H : (0:ℝ) < ((a:ℝ)+d-1)*((a:ℝ)+d-2) := mul_pos (by linarith) (by linarith)
  have eq : den a d * (((a:ℝ)^2*u-(d:ℝ)^2*v)/((a:ℝ)+d)^2) =
      ((a:ℝ)+d-1)*((a:ℝ)^2*u-(d:ℝ)^2*v) := by unfold den; field_simp
  unfold ok at *
  rw [eq]
  unfold den at hu hv
  constructor
  · apply le_of_mul_le_mul_right _ H
    nlinarith only [B, mul_le_mul_of_nonneg_left hu.1 (sq_nonneg (a:ℝ)),
      mul_le_mul_of_nonneg_left hv.2 (sq_nonneg (d:ℝ))]
  · apply le_of_mul_le_mul_right _ H
    nlinarith only [B, mul_le_mul_of_nonneg_left hu.2 (sq_nonneg (a:ℝ)),
      mul_le_mul_of_nonneg_left hv.1 (sq_nonneg (d:ℝ))]

theorem envelope (k a d : ℕ) (h : k+2 ≤ a+d) : ok a d (e (k+2) a d) := by
  induction k generalizing a d with
  | zero => exact start a d h
  | succ k ih =>
    rw [e]
    by_cases ha : a=0
    · subst a
      have hd : 1 ≤ d := by omega
      have hp : (0:ℝ) < d := by exact_mod_cast hd
      simp only [Nat.cast_zero, zero_add, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_sub]
      have hm := rightEnd (k+2) (d-1) (by omega)
      unfold ok N den
      simp only [zero_add, zero_sub]
      have hh : (3:ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
      rcases hm with hm|hm <;> rw [hm] <;> constructor <;> field_simp <;>
        nlinarith [mul_nonneg (sq_nonneg (d:ℝ)) (show 0 ≤ (d:ℝ)-1 by linarith)]
    by_cases hd : d=0
    · subst d
      have hp : (0:ℝ) < a := by exact_mod_cast (show 1 ≤ a by omega)
      rw [leftEnd (k+2) (a-1) (by omega)]
      unfold ok N den
      simp only [Nat.cast_zero, add_zero, sub_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
      have hh : (3:ℝ) ≤ a := by exact_mod_cast (show 3 ≤ a by omega)
      constructor <;> field_simp <;> nlinarith [mul_nonneg (sq_nonneg (a:ℝ)) (show 0 ≤ (a:ℝ)-1 by linarith)]
    have t1 := ih (a-1) d (by omega)
    have t2 := ih a (d-1) (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one] at t1
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at t2
    exact step a d _ _ (by omega) (by omega) (by omega) t1 t2
#print axioms envelope
end Spectrum

namespace Spectrum
theorem normalized (k a d : ℕ) (h : k+2 ≤ a+d) :
    let m : ℝ := (a:ℝ)+d
    let r := ((a:ℝ)-d)/m
    let b := 1/(2*m-2) + (1-1/(2*m-2))*r^2;
    -b ≤ e (k+2) a d ∧ e (k+2) a d ≤ b := by
  have hp : (2:ℝ) ≤ (a:ℝ)+d := by exact_mod_cast (show 2 ≤ a+d by omega)
  have hm : (0:ℝ) < (a:ℝ)+d := by linarith
  have hx : (0:ℝ) < (a:ℝ)+d-1 := by linarith
  have hz : (0:ℝ) < 2*((a:ℝ)+d)-2 := by linarith
  have hd : 0 < den a d := mul_pos (pow_pos hm _) hx
  have eq : den a d * (1/(2*((a:ℝ)+d)-2) + (1-1/(2*((a:ℝ)+d)-2))*(((a:ℝ)-d)/((a:ℝ)+d))^2) =
      N a d := by
    unfold den N
    field_simp
    ring
  have hh := envelope k a d h
  dsimp only
  constructor
  · apply le_of_mul_le_mul_left _ hd
    rw [mul_neg, eq]
    exact hh.1
  · apply le_of_mul_le_mul_left _ hd
    rw [eq]
    exact hh.2
#print axioms normalized
end Spectrum

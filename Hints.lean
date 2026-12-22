import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace Hints
open Finset
variable {A B D K R : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype K] [Fintype R]

def E (p f : A → ℝ) := ∑ i, p i * f i
def dot (v w : R → ℝ) := ∑ i, v i * w i
structure Law (p : A → ℝ) : Prop where
  pos : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

theorem mono {p : A → ℝ} (hp : Law p) {f g : A → ℝ} (h : ∀ i, f i ≤ g i) :
    E p f ≤ E p g := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.pos i)

theorem const {p : A → ℝ} (hp : Law p) (t : ℝ) : E p (fun _ => t) = t := by
  rw [E, ← sum_mul, hp.total, one_mul]

theorem scale (p f : A → ℝ) (c : ℝ) :
    E p (fun i => c * f i) = c * E p f := by
  unfold E
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem add (p f g : A → ℝ) : E p (fun i => f i + g i) = E p f + E p g := by
  simp only [E, mul_add, sum_add_distrib]

theorem swap (p : A → ℝ) (q : B → ℝ) (f : A → B → ℝ) :
    E p (fun i => E q (f i)) = E q (fun j => E p (fun i => f i j)) := by
  simp only [E, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem linearSum (p : A → ℝ) (f : A → K → ℝ) :
    E p (fun i => ∑ k, f i k) = ∑ k, E p (fun i => f i k) := by
  simp only [E, mul_sum]
  rw [sum_comm]

theorem cs (p f g : A → ℝ) (hp : Law p) :
    (E p (fun i => f i * g i))^2 ≤ E p (fun i => f i ^ 2) * E p (fun i => g i ^ 2) := by
  let h := fun i j => (f i * g j - f j * g i)^2
  have u : E p (fun i => E p (fun j => 0)) ≤ E p (fun i => E p (h i)) :=
    mono hp fun i => mono hp fun j => sq_nonneg _
  simp only [const hp] at u
  have eq : E p (fun i => E p (h i)) =
      2 * (E p (fun i => f i^2) * E p (fun i => g i^2)
        - (E p (fun i => f i * g i))^2) := by
    have hi : ∀ i, E p (h i) = f i ^ 2 * E p (fun j => g j ^ 2) +
        g i ^ 2 * E p (fun j => f j ^ 2) + (-2 * f i * g i) * E p (fun j => f j*g j) := by
      intro i
      rw [← scale, ← scale, ← scale, ← add, ← add]
      congr 1
      funext j
      unfold h
      ring
    simp_rw [hi]
    rw [add, add]
    simp only [show ∀ i, -2*f i*g i = (f i*g i)*(-2) by intro i; ring, E, ← mul_assoc, ← sum_mul]
    ring
  linarith

def form (p : A → ℝ) (k : A → A → ℝ) (a : A → ℝ) :=
    E p fun i => E p fun j => k i j * a i * a j

def avg (p a : A → ℝ) (v : A → R → ℝ) (r : R) := E p fun i => a i * v i r

theorem first (p : A → ℝ) (v : A → R → ℝ) (a : A → ℝ) (l : ℝ)
    (hp : Law p) (hl : 0 ≤ l)
    (ray : ∀ u, E p (fun i => (dot (v i) u)^2) ≤ l * dot u u) :
    form p (fun i j => dot (v i) (v j)) a ≤ l * E p (fun i => a i ^ 2) := by
  let u := avg p a v
  have eq : ∀ i, E p (fun j => dot (v i) (v j)*a i*a j) = a i*dot (v i) u := by
    intro i
    simp only [u, avg, dot, E, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have norm : E p (fun i => a i*dot (v i) u) = dot u u := by
    unfold dot
    simp only [E, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    change _ = (∑ i, p i * (a i * v i r)) * u r
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  unfold form
  simp_rw [eq]
  rw [norm]
  have b := cs p a (fun i => dot (v i) u) hp
  rw [norm] at b
  have h : 0 ≤ E p (fun i => a i ^ 2) := sum_nonneg fun i _ => mul_nonneg (hp.pos i) (sq_nonneg _)
  have d := b.trans (mul_le_mul_of_nonneg_left (ray u) h)
  by_contra! bad
  have ht := lt_of_le_of_lt (mul_nonneg hl h) bad
  nlinarith [mul_lt_mul_of_pos_right bad ht]

theorem schur (p : A → ℝ) (k env : A → A → ℝ) (a : A → ℝ) (l : ℝ)
    (hp : Law p) (bound : ∀ i j, -env i j ≤ k i j ∧ k i j ≤ env i j)
    (sym : ∀ i j, env i j = env j i) (row : ∀ i, E p (env i) ≤ l) :
    form p k a ≤ l * E p (fun i => a i ^ 2) := by
  let t := fun i j => env i j * (a i)^2
  have h : E p (fun i => E p (t i)) ≤ l * E p (fun i => a i^2) := by
    rw [← scale]
    apply mono hp
    intro i
    have e : E p (t i) = E p (env i) * a i^2 := by
      simp only [t, E, mul_assoc, sum_mul]
    rw [e]
    exact mul_le_mul_of_nonneg_right (row i) (sq_nonneg _)
  have g : E p (fun i => E p (fun j => k i j * a i * a j + k i j * a i * a j)) ≤
      E p (fun i => E p (fun j => t i j + t j i)) := by
    refine mono hp fun i => mono hp fun j => ?_
    unfold t
    rw [sym j i]
    have e1 := sub_nonneg.mpr (bound i j).2
    have e2 := sub_nonneg.mpr (bound i j).1
    nlinarith only [mul_nonneg e1 (sq_nonneg (a i + a j)), mul_nonneg e2 (sq_nonneg (a i - a j))]
  simp only [add] at g
  have sw := swap p p t
  unfold form
  linarith

#print axioms first
#print axioms schur


def energy (p : A → ℝ) (a : A → D → ℝ) := E p fun i => dot (a i) (a i)
def block (k : A → A → ℝ) (a : A → D → ℝ) (i j : A) := k i j * dot (a i) (a j)
def pair (p : A → ℝ) (c : A → A → ℝ) := E p fun i => E p (fun j => c i j)

theorem vector (p : A → ℝ) (k : A → A → ℝ) (a : A → D → ℝ) (l : ℝ)
    (h : ∀ f, form p k f ≤ l * E p (fun i => f i ^ 2)) :
    pair p (block k a) ≤ l * energy p a := by
  unfold pair block energy dot
  simp only [mul_sum, linearSum, ← sq]
  exact sum_le_sum fun d _ => by
    simpa only [form, mul_assoc] using h (fun i => a i d)

def kernel (x : A → R → ℝ) (i j : A) := dot (x i) (x j)
def cap (c l : ℝ) := c + (1-c)*l

theorem higher (p : A → ℝ) (x : A → R → ℝ) (k : A → A → ℝ) (c l : ℝ)
    (hp : Law p) (hc : c ≤ 1) (unit : ∀ i, dot (x i) (x i) = 1)
    (ray : ∀ u, E p (fun i => (dot (x i) u)^2) ≤ l * dot u u)
    (b : ∀ i j, -cap c (kernel x i j ^ 2) ≤ k i j ∧ k i j ≤ cap c (kernel x i j ^ 2)) :
    ∀ a, form p k a ≤ cap c l * E p (fun i => a i ^ 2) := by
  intro a
  apply schur p k (fun i j => cap c (kernel x i j ^ 2)) a _ hp b
  · intro i j
    simp only [kernel, dot, mul_comm]
  · intro i
    have hi := ray (x i)
    rw [unit, mul_one] at hi
    unfold cap kernel
    rw [add, scale, const hp]
    have hd : ∀ j, dot (x i) (x j) = dot (x j) (x i) := by
      intro j
      simp only [dot, mul_comm]
    simp_rw [hd]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hc)) _

-- T may vary with the input. w is the rule law. Centering is inside each row.
def center (w : B → ℝ) (T : A → B → D → ℝ) (i : A) (s : B) (d : D) :=
    T i s d - E w (fun t => T i t d)

def gain (p : A → ℝ) (w : B → ℝ) (T : A → B → D → ℝ) :=
    E w fun s => ∑ d, (E p fun i => T i s d - E w (fun t => T i t d)) ^ 2
def cov (w : B → ℝ) (T : A → B → D → ℝ) (i j : A) :=
    E w fun s => dot (center w T i s) (center w T j s)

theorem expand (p : A → ℝ) (w : B → ℝ) (T : A → B → D → ℝ) :
    gain p w T = pair p (cov w T) := by
  have sqe : ∀ f, (E p f)^2 = E p (fun i => E p (fun j => f i*f j)) := by
    intro f
    simp only [E, sq, sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [gain, sqe, pair, cov, dot, center, linearSum]
  refine sum_congr rfl fun d _ => ?_
  rw [swap w p]
  congr 1
  funext i
  rw [swap w p]

theorem variance (w f : B → ℝ) (hw : Law w) :
    E w (fun s => (f s - E w f)^2) + (E w f)^2 = E w (fun s => f s ^ 2) := by
  simp_rw [show ∀ s, (f s - E w f)^2 = f s^2 + (-2 * E w f)*f s + (E w f)^2 by intro s; ring]
  rw [add, add, const hw, scale]
  ring

omit [Fintype A] in
theorem diagonal (w : B → ℝ) (T : A → B → D → ℝ) (hw : Law w)
    (unit : ∀ i s, dot (T i s) (T i s) ≤ 1) (i : A) : cov w T i i ≤ 1 := by
  have u : E w (fun s => dot (T i s) (T i s)) ≤ 1 :=
    (mono hw (unit i)).trans_eq (const hw _)
  apply le_trans _ u
  simp only [cov, dot, center, linearSum, ← sq]
  refine sum_le_sum fun d _ => ?_
  have a := variance w (fun s => T i s d) hw
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) a.le

-- The spectral input is a pairwise identity and unit diagonal kernels.
-- The dimension of the first and higher coefficient arrays need not equal D.
theorem cell {J : Type} [Fintype J] (p : A → ℝ) (w : B → ℝ) (T : A → B → D → ℝ)
    (x : A → R → ℝ) (a : A → J → ℝ) (k : K → A → A → ℝ) (v : K → A → J → ℝ)
    (c l : ℝ) (hp : Law p) (hw : Law w)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hl : 0 ≤ l) (hl1 : l ≤ 1)
    (ht : ∀ i s, dot (T i s) (T i s) ≤ 1)
    (hx : ∀ i, dot (x i) (x i) = 1) (hk : ∀ t i, k t i i = 1)
    (ray : ∀ u, E p (fun i => (dot (x i) u)^2) ≤ l * dot u u)
    (b : ∀ t i j, -cap c (kernel x i j ^ 2) ≤ k t i j ∧ k t i j ≤ cap c (kernel x i j ^ 2))
    (spec : ∀ i j, cov w T i j = block (kernel x) a i j + ∑ t, block (k t) (v t) i j) :
    gain p w T ≤ cap c l := by
  have u : energy p a + ∑ t, energy p (v t) ≤ 1 := by
    have e := mono hp (diagonal w T hw ht)
    simp only [spec, block, kernel, hk, hx, one_mul, add, linearSum, const hp] at e
    exact e
  have m : l ≤ cap c l := by unfold cap; nlinarith
  have z := vector p (kernel x) a (cap c l) (fun f =>
    (first p x f l hp hl ray).trans (mul_le_mul_of_nonneg_right m
      (sum_nonneg fun i _ => mul_nonneg (hp.pos i) (sq_nonneg _))))
  have q := sum_le_sum (s := univ) (fun t _ =>
    vector p (k t) (v t) _ (higher p x (k t) c l hp hc1 hx ray (b t)))
  rw [← mul_sum] at q
  have e := add_le_add z q
  rw [← mul_add] at e
  have f := e.trans (mul_le_mul_of_nonneg_left u (hl.trans m))
  rw [mul_one] at f
  rw [expand]
  simp only [pair, spec, add, linearSum]
  exact f

#print axioms vector
#print axioms higher
#print axioms expand
#print axioms diagonal
#print axioms cell
end Hints

namespace Hints
open Finset
variable {A B D R K J : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype R] [Fintype K] [Fintype J]

-- Array certificate for a partition. The common A can include rows of weight zero.
structure Partition (A B D R K J : Type) [Fintype A] [Fintype B] [Fintype D]
    [Fintype R] [Fintype K] [Fintype J] (c : ℝ) where
  p : A → ℝ
  w : B → ℝ
  T : A → B → D → ℝ
  x : A → R → ℝ
  a : A → J → ℝ
  k : K → A → A → ℝ
  v : K → A → J → ℝ
  l : ℝ
  hp : Law p
  hw : Law w
  hl : 0 ≤ l
  hl1 : l ≤ 1
  ht : ∀ i s, dot (T i s) (T i s) ≤ 1
  hx : ∀ i, dot (x i) (x i) = 1
  hk : ∀ t i, k t i i = 1
  ray : ∀ u, E p (fun i => (dot (x i) u)^2) ≤ l * dot u u
  b : ∀ t i j, -cap c (kernel x i j ^ 2) ≤ k t i j ∧ k t i j ≤ cap c (kernel x i j ^ 2)
  spec : ∀ i j, cov w T i j = block (kernel x) a i j + ∑ t, block (k t) (v t) i j

variable {I : Type} [Fintype I]

theorem globalUpper (c L : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (q : I → ℝ) (hq : Law q) (F : I → Partition A B D R K J c)
    (cover : E q (fun i => (F i).l) ≤ L) :
    E q (fun i => gain (F i).p (F i).w (F i).T) ≤ L + (1-L)*c := by
  have b : ∀ i, gain (F i).p (F i).w (F i).T ≤ cap c (F i).l :=
    fun i => cell _ _ _ _ _ _ _ _ _ (F i).hp (F i).hw hc hc1 (F i).hl (F i).hl1
      (F i).ht (F i).hx (F i).hk (F i).ray (F i).b (F i).spec
  apply (mono hq b).trans
  unfold cap
  rw [add, scale, const hq]
  linarith [mul_le_mul_of_nonneg_left cover (sub_nonneg.mpr hc1)]

theorem jensen (p f : A → ℝ) (hp : Law p) : (E p f)^2 ≤ E p (fun i => f i ^ 2) := by
  have v := variance p f hp
  exact (le_add_of_nonneg_left (sum_nonneg fun i _ => mul_nonneg (hp.pos i)
    (sq_nonneg (f i - E p f)))).trans_eq v

theorem project (z u : R → ℝ) (hu : dot u u = 1) : (dot z u)^2 ≤ dot z z := by
  have t := sum_nonneg (s := univ) (fun i _ => sq_nonneg (z i - dot z u*u i))
  simp only [sub_sq, mul_pow, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    show ∀ i, 2*z i*(dot z u*u i) = (2*dot z u)*(z i*u i) by intro i; ring] at t
  simp only [sq] at t
  change 0 ≤ dot z z - 2*dot z u * dot z u + dot z u * dot z u * dot u u at t
  rw [hu] at t
  nlinarith

-- The sign is used by the label. The refined encoder sends its value as well.
theorem refineSign (r s : A → ℝ) (z : A → R → ℝ) (hr : Law r)
    (hs : ∀ i, s i ^ 2 = 1) :
    dot (avg r s z) (avg r s z) ≤ E r (fun i => dot (z i) (z i)) := by
  unfold dot
  rw [linearSum]
  refine sum_le_sum fun d _ => ?_
  have b := jensen r (fun i => s i*z i d) hr
  simp only [mul_pow, hs, one_mul] at b
  simpa only [avg, sq] using b

theorem sandwich (L S Q Qplus c eps : ℝ) (q : I → ℝ) (hq : Law q)
    (r s : I → A → ℝ) (z : I → A → R → ℝ) (u : I → R → ℝ)
    (hr : ∀ i, Law (r i)) (hs : ∀ i j, s i j ^ 2 = 1) (hu : ∀ i, dot (u i) (u i) = 1)
    (direct : Q ≤ S) (upper : S ≤ L + (1-L)*c)
    (oriented : E q (fun i => dot (avg (r i) (s i) (z i)) (avg (r i) (s i) (z i))) ≤ S)
    (refined : E q (fun i => E (r i) (fun j => dot (z i j) (z i j))) ≤ Qplus)
    (poincare : L - (E q (fun i => dot (avg (r i) (s i) (z i)) (u i)))^2 ≤ eps)
    (hc : 0 ≤ c) (hL : 0 ≤ L) :
    Q ≤ S ∧ L-eps ≤ S ∧ S ≤ L+(1-L)*c ∧ S ≤ Qplus+eps+c := by
  have g := (jensen q (fun i => dot (avg (r i) (s i) (z i)) (u i)) hq).trans
    (mono hq (fun i => project (avg (r i) (s i) (z i)) (u i) (hu i)))
  have a := g.trans oriented
  have b := g.trans ((mono hq (fun i => refineSign (r i) (s i) (z i) (hr i) (hs i))).trans refined)
  exact ⟨direct, by linarith, upper, by nlinarith⟩

-- Algebra for a cylinder after r raw reads. l is the unread length.
theorem cylinder (n r l z : ℝ) (hn : 8 ≤ n) (hr : 3 ≤ r) (hl : 2 ≤ l)
    (len : n = r+l) (hz : r ≤ n*z) (hz1 : z ≤ 1) :
    (1-z)/(l-1) < z ∧ cap (1/(n-2)) (z^2 + (1-z)^2/(l-1)) ≤ z ∧
    (z < 1 → cap (1/(n-2)) (z^2 + (1-z)^2/(l-1)) < z) := by
  have hn' : 0 < n := by linarith
  have hl' : 0 < l-1 := by linarith
  have hk : n*(n+l-4) < (n-3)*l*r := by
    have d : 0 ≤ (n-3)*(l-2)*(r-3) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    rw [show r = n-l by linarith] at d ⊢
    nlinarith [sq_nonneg (n-8), mul_nonneg (show 0 ≤ n-8 by linarith) (show 0 ≤ l-2 by linarith)]
  have t : n+l-4 < (n-3)*l*z := by
    apply lt_of_mul_lt_mul_left _ hn'.le
    nlinarith only [hk, mul_le_mul_of_nonneg_left hz (show 0 ≤ (n-3)*l from
      mul_nonneg (by linarith) (by linarith))]
  constructor
  · rw [div_lt_iff₀ hl']
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ n-3 by linarith)]
  · unfold cap
    have : 0 < n-2 := by linarith
    constructor
    · field_simp
      nlinarith only [mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr t.le)]
    · intro hzlt
      field_simp
      nlinarith only [mul_pos (sub_pos.mpr hzlt) (sub_pos.mpr t)]

#print axioms globalUpper
#print axioms jensen
#print axioms project
#print axioms refineSign
#print axioms sandwich
#print axioms cylinder
end Hints


namespace Hints
open Finset
variable {A B D J : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype J]

-- Diagonal cross-moments of spherical basis evaluations imply the block identity.
-- Repeated indices for target coordinates can be padded by zeros.
theorem harmonics [DecidableEq J] (w : B → ℝ) (v z : J → B → ℝ)
    (a b r : J → ℝ)
    (cross : ∀ i j, E w (fun s => v i s*z j s) = if i=j then r i else 0) :
    E w (fun s => (∑ i, a i * v i s) * (∑ j, b j * z j s)) =
      ∑ i, r i*a i*b i := by
  have h : ∀ i j, E w (fun s => a i*v i s*(b j*z j s)) =
      a i*b j*(if i=j then r i else 0) := by
    intro i j
    rw [← cross, ← scale]
    congr 1
    funext s
    ring
  simp only [sum_mul, mul_sum, linearSum, h]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · rw [if_pos rfl]; ring
  · intro j _ hj
    rw [if_neg hj, mul_zero]
  · simp

theorem positivePart (p : A → ℝ) (f : A → ℝ) (t : A → A)
    (inv : ∀ i, t (t i) = i) (pres : ∀ h, E p (fun i => h (t i)) = E p h) :
    E p (fun i => (f i - f (t i))^2) =
      2 * E p (fun i => (max (f i - f (t i)) 0)^2) := by
  let h := fun i => max (f i - f (t i)) 0 ^ 2
  have eq : ∀ i, (f i - f (t i))^2 = h i + h (t i) := by
    intro i
    unfold h
    rw [inv]
    by_cases z : f i ≤ f (t i)
    · rw [max_eq_right (sub_nonpos.mpr z), max_eq_left (sub_nonneg.mpr z)]
      ring
    · have q := le_of_not_ge z
      rw [max_eq_left (sub_nonneg.mpr q), max_eq_right (sub_nonpos.mpr q)]
      ring
  simp_rw [eq]
  rw [add, pres, two_mul]
  
theorem swapBound (p : A → ℝ) (hp : Law p) (f : A → ℝ) (t : J → A → A)
    (inv : ∀ j i, t j (t j i) = i) (pres : ∀ j h, E p (fun i => h (t j i)) = E p h)
    (n : ℝ) (hn : 2 ≤ n)
    (gap : 4*(n-1)*(E p (fun i => f i ^ 2) - (E p f)^2) ≤
      ∑ j, E p (fun i => (f i - f (t j i))^2))
    (localCap : ∀ i, (∑ j, (max (f i - f (t j i)) 0)^2) ≤ 4*n) :
    (E p (fun i => f i ^ 2) - (E p f)^2)/n ≤ 2/(n-1) := by
  simp_rw [fun j => positivePart p f (t j) (inv j) (pres j)] at gap
  rw [← mul_sum, ← linearSum] at gap
  have a := mono hp localCap
  rw [const hp] at a
  have h1 : 0 < n-1 := by linarith
  have h2 : 0 < n := by linarith
  rw [div_le_div_iff₀ h2 h1]
  linarith

theorem dispersion (u : D → ℝ) (h : ∑ i, u i^2 = 1) :
    (∑ i, ∑ j, (u i - u j)^2) ≤ 2*(Fintype.card D : ℝ) := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    card_univ, nsmul_eq_mul, h, mul_one, ← sum_mul]
  nlinarith [sq_nonneg (∑ i, u i)]

-- Conditional on a control vector v, isotropy and fixed radius suffice.
theorem noise (p : A → ℝ) (hp : Law p) (Z : A → D → ℝ) (v : D → ℝ) (m : ℝ)
    (unbiased : ∀ j, E p (fun i => Z i j) = v j)
    (second : E p (fun i => dot (Z i) (Z i)) = m*dot v v) :
    E p (fun i => ∑ j, (Z i j - v j)^2) = (m-1)*dot v v := by
  have t : ∀ j, E p (fun i => (Z i j - v j)^2) =
      E p (fun i => (Z i j)^2) - (v j)^2 := by
    intro j
    have h := variance p (fun i => Z i j) hp
    rw [unbiased] at h
    linarith
  rw [linearSum]
  simp_rw [t]
  rw [sum_sub_distrib, ← linearSum]
  simp only [dot, ← sq] at *
  linarith

#print axioms harmonics
#print axioms positivePart
#print axioms swapBound
#print axioms dispersion
#print axioms noise
end Hints

namespace Hints
variable {A : Type} [Fintype A]

-- The normalized best absolute projection is bounded by a plus a positive excess.
-- The first and second moment budgets come from the cap estimate.
theorem uniformGap (p M U : A → ℝ) (hp : Law p) (n a C S Q : ℝ)
    (hm : ∀ i, 0 ≤ M i ∧ M i ≤ a+U i)
    (hn : 0 < n)
    (h₁ : n*a*E p U ≤ C) (h₂ : n * E p (fun i => U i ^ 2) ≤ C)
    (upper : S ≤ E p (fun i => M i ^ 2) + C/n)
    (lower : n*(a^2-Q) ≤ C) : S-Q ≤ 5*C/n := by
  have g := mono hp (f := fun i => M i^2) (g := fun i => a^2 + 2*a*U i + U i^2)
    (fun i => by nlinarith [(hm i).1,(hm i).2])
  rw [add, add, scale, const hp] at g
  have b : n * E p (fun i => M i ^ 2) ≤ n*a^2+3*C := by
    nlinarith only [mul_le_mul_of_nonneg_left g hn.le, h₁, h₂]
  have d : (S - E p (fun i => M i ^ 2))*n ≤ C :=
    (le_div_iff₀ hn).mp (by linarith)
  rw [le_div_iff₀ hn]
  nlinarith only [lower,b,d]

#print axioms uniformGap
end Hints

namespace Hints
open Finset
variable {A R : Type} [Fintype A] [Fintype R]
def value (p s : A → ℝ) (x : A → R → ℝ) (u : R → ℝ) :=
    E p (fun i => 2*s i*dot (x i) u - dot u u)
theorem centroid (p s : A → ℝ) (x : A → R → ℝ) (u : R → ℝ) (hp : Law p) :
    let z := avg p s x
    value p s x u + (∑ j, (u j - z j)^2) = dot z z := by
  dsimp only
  have t : E p (fun i => 2*s i*dot (x i) u) = 2*dot (avg p s x) u := by
    simp only [E, dot, avg, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have v : value p s x u = 2*dot (avg p s x) u - dot u u := by
    unfold value
    rw [← t, ← const hp (dot u u)]
    simp only [E, mul_sub, sum_sub_distrib, ← sum_mul, hp.total, one_mul]
  rw [v]
  simp only [dot, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem signGain (t : ℝ) :
    (∀ s : ℝ, s^2=1 → s*t ≤ |t|) ∧ ∃ s : ℝ, s^2=1 ∧ s*t=|t| := by
  constructor
  · intro s hs
    have h : s=1 ∨ s= -1 := by
      have t : (s-1)*(s+1)=0 := by nlinarith
      rcases mul_eq_zero.mp t with h|h
      · left; linarith
      · right; linarith
    rcases h with rfl|rfl
    · simpa using le_abs_self t
    · simpa using neg_le_abs t
  · by_cases h : 0 ≤ t
    · exact ⟨1, by ring, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, by ring, by rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]⟩

-- Clipping at zero requires a separate bound on the contribution of negative maxima.
theorem negativeMax (w z : A → ℝ) (p : A → ℝ) (hp : Law p) (best : ∀ i, z i ≤ w i)
    (flag : A → ℝ) (pos : ∀ i, 0 ≤ flag i)
    (others : ∀ i, w i < 0 → flag i = 1)
    (indep : E p (fun i => |z i| * flag i) = E p (fun i => |z i|) * E p flag) :
    E p (fun i => max (-w i) 0) ≤ E p (fun i => |z i|) * E p flag := by
  rw [← indep]
  apply mono hp
  intro i
  by_cases h : w i < 0
  · rw [others i h, mul_one, max_eq_left (neg_nonneg.mpr h.le)]
    exact (neg_le_neg (best i)).trans (neg_le_abs _)
  · rw [max_eq_right (neg_nonpos.mpr (le_of_not_gt h))]
    exact mul_nonneg (abs_nonneg _) (pos i)
#print axioms centroid
#print axioms signGain
#print axioms negativeMax
end Hints

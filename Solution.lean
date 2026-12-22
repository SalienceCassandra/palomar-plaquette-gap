module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Group
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Single plaquette with a finite structure group

Orient four edges in cyclic order. Independent gauge transformations act at
the four vertices. We first identify the invariant real functions with
class functions of the holonomy. Averaging any one edge then gives the
same group mean. Thus the four electric refresh rates add in this sector.

The group need not be abelian. These formulas concern a finite model with
uniform link refresh, with no continuum or spatial volume limit.
-/

@[expose] public noncomputable section
namespace Plaquette

variable {G : Type*}

/-- Arithmetic mean with respect to the uniform probability measure. -/
def avg [Fintype G] (f : G → ℝ) : ℝ := (∑ x, f x) / (Fintype.card G : ℝ)

/-- Uniform refresh generator with rate κ, plus a diagonal potential. -/
def ham [Fintype G] (κ : ℝ) (V f : G → ℝ) (x : G) : ℝ :=
  κ * (f x - avg f) + V x * f x

variable [Group G]

/-- A real function on the group that is constant on conjugacy classes. -/
def IsClass (f : G → ℝ) : Prop := ∀ a x, f (a * x * a⁻¹) = f x

/-- Gauge invariance under independent rotations at the four vertices. -/
def Invariant (F : G → G → G → G → ℝ) : Prop :=
  ∀ a b c d g h k l, F (a*g*b⁻¹) (b*h*c⁻¹) (c*k*d⁻¹) (d*l*a⁻¹) = F g h k l

/-- Evaluation on the ordered product of the four oriented edges. -/
def pull (f : G → ℝ) (g h k l : G) : ℝ := f (g*h*k*l)

/-- Fix the first three links to the identity. -/
def restrict (F : G → G → G → G → ℝ) (x : G) : ℝ := F 1 1 1 x

theorem restrict_pull (f : G → ℝ) : restrict (pull f) = f := by
  funext x
  simp [restrict, pull]

theorem invariant_pull {f : G → ℝ} (hf : IsClass f) : Invariant (pull f) := by
  intro a b c d g h k l
  unfold pull
  rw [show a*g*b⁻¹ * (b*h*c⁻¹) * (c*k*d⁻¹) * (d*l*a⁻¹) =
    a * (g*h*k*l) * a⁻¹ by group]
  exact hf a _

/-- The three fixed edges give a canonical representative up to conjugation. -/
theorem invariant_iff (F : G → G → G → G → ℝ) :
    Invariant F ↔ IsClass (restrict F) ∧ F = pull (restrict F) := by
  constructor
  · intro hF
    constructor
    · intro a x
      simpa [restrict] using hF a a a a 1 1 1 x
    · funext g h k l
      simpa [pull, restrict] using (hF 1 g (g*h) (g*h*k) g h k l).symm
  · rintro ⟨hf, hF⟩
    rw [hF]
    exact invariant_pull hf

variable [Fintype G]

/-- Each edge parametrizes the holonomy bijectively with the other three fixed. -/
theorem edge_means (f : G → ℝ) (g h k l : G) :
    avg (fun x => pull f x h k l) = avg f ∧
    avg (fun x => pull f g x k l) = avg f ∧
    avg (fun x => pull f g h x l) = avg f ∧
    avg (fun x => pull f g h k x) = avg f := by
  unfold avg pull
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals apply congrArg (fun z : ℝ => z / (Fintype.card G : ℝ))
  · exact Equiv.sum_comp (((Equiv.mulRight h).trans (Equiv.mulRight k)).trans (Equiv.mulRight l)) f
  · exact Equiv.sum_comp (((Equiv.mulLeft g).trans (Equiv.mulRight k)).trans (Equiv.mulRight l)) f
  · exact Equiv.sum_comp ((Equiv.mulLeft (g*h)).trans (Equiv.mulRight l)) f
  · exact Equiv.sum_comp (Equiv.mulLeft (g*h*k)) f

/-- Sum of four single-link refresh terms and a potential evaluated on holonomy. -/
def fullHam (p q r s : ℝ) (V : G → ℝ) (F : G → G → G → G → ℝ) (g h k l : G) : ℝ :=
  p * (F g h k l - avg (fun x => F x h k l)) +
  q * (F g h k l - avg (fun x => F g x k l)) +
  r * (F g h k l - avg (fun x => F g h x l)) +
  s * (F g h k l - avg (fun x => F g h k x)) +
  V (g*h*k*l) * F g h k l

/-- Exact reduction of the four-link Hamiltonian on functions of holonomy. -/
theorem fullHam_pull (p q r s : ℝ) (V f : G → ℝ) :
    fullHam p q r s V (pull f) = pull (ham (p+q+r+s) V f) := by
  funext g h k l
  obtain ⟨a,b,c,d⟩ := edge_means f g h k l
  unfold fullHam
  rw [a,b,c,d]
  unfold pull ham
  ring

/-- A class potential preserves the gauge-invariant sector. -/
theorem invariant_fullHam (p q r s : ℝ) {V : G → ℝ} (hV : IsClass V)
    {F : G → G → G → G → ℝ} (hF : Invariant F) :
    Invariant (fullHam p q r s V F) := by
  obtain ⟨hf, heq⟩ := (invariant_iff F).mp hF
  rw [heq, fullHam_pull]
  apply invariant_pull
  intro a x
  simp only [ham, hf a x, hV a x]

end Plaquette

end

@[expose] public noncomputable section
namespace Plaquette

variable {G : Type*} [Group G] [Fintype G]

/-- Normalized inner product over all four links with independent uniform measures. -/
def linkInner (F K : G → G → G → G → ℝ) : ℝ :=
  avg fun g => avg fun h => avg fun k => avg fun l => F g h k l * K g h k l

/-- The holonomy pullback preserves the normalized inner product. In particular
it preserves orthogonality and the squared norm of every real function. -/
theorem pull_isometry (f u : G → ℝ) :
    linkInner (pull f) (pull u) = avg (fun x => f x * u x) := by
  have hc (b : ℝ) : avg (fun _ : G => b) = b := by
    have hn : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hn]
  have h (g h k : G) :
      avg (fun l => pull f g h k l * pull u g h k l) = avg (fun x => f x * u x) :=
    (edge_means (fun x => f x * u x) g h k 1).2.2.2
  simp only [linkInner, h, hc]

omit [Fintype G] in
/-- The nonzero condition survives the passage from one link to the full square. -/
theorem pull_ne_zero_iff (f : G → ℝ) : pull f ≠ 0 ↔ f ≠ 0 := by
  constructor
  · intro h e
    apply h
    rw [e]
    rfl
  · intro h e
    apply h
    rw [← restrict_pull f, e]
    rfl

/-- The eigenvalue equation holds after lifting exactly when it holds on the group. -/
theorem pull_eigen_iff (p q r s : ℝ) (V f : G → ℝ) (E : ℝ) :
    (∀ g h k l, fullHam p q r s V (pull f) g h k l = E * pull f g h k l) ↔
    (∀ x, ham (p+q+r+s) V f x = E * f x) := by
  rw [fullHam_pull]
  constructor
  · intro h x
    simpa [pull] using h 1 1 1 x
  · intro h g j k l
    exact h (g*j*k*l)

/-- Equality of the gauge-invariant and class-function eigenvalue sets. -/
theorem invariant_eigen_iff (p q r s : ℝ) (V : G → ℝ) (E : ℝ) :
    (∃ F : G → G → G → G → ℝ, F ≠ 0 ∧ Invariant F ∧
      ∀ g h k l, fullHam p q r s V F g h k l = E * F g h k l) ↔
    (∃ f : G → ℝ, f ≠ 0 ∧ IsClass f ∧ ∀ x, ham (p+q+r+s) V f x = E * f x) := by
  constructor
  · rintro ⟨F,h0,hg,he⟩
    obtain ⟨hc,hr⟩ := (invariant_iff F).mp hg
    refine ⟨restrict F, (pull_ne_zero_iff _).mp ?_, hc, (pull_eigen_iff p q r s V _ E).mp ?_⟩
    · rwa [← hr]
    · rwa [← hr]
  · rintro ⟨f,h0,hc,he⟩
    exact ⟨pull f, (pull_ne_zero_iff f).mpr h0, invariant_pull hc,
      (pull_eigen_iff p q r s V f E).mpr he⟩

end Plaquette

end

@[expose] public noncomputable section
namespace Plaquette

/-- If the zero set contains the identity and a second point, it supports
a nonzero class function of mean zero. Uniform refresh acts there by κ. -/
theorem edge_mode {G : Type*} [Group G] [Fintype G] {V : G → ℝ}
    (c : IsClass V) (h1 : V 1 = 0) (hz : ∃ x : G, x ≠ 1 ∧ V x = 0) (κ : ℝ) :
    ∃ f : G → ℝ, f ≠ 0 ∧ IsClass f ∧ ∀ x, ham κ V f x = κ * f x := by
  classical
  let z (x : G) : ℝ := if V x = 0 then 1 else 0
  let f (x : G) : ℝ := (if x = 1 then ∑ y, z y else 0) - z x
  have hmean : avg f = 0 := by
    have step : (∑ x : G, if x = 1 then ∑ y, z y else 0) = ∑ y, z y := by
      rw [Finset.sum_eq_single (1 : G)]
      · simp
      · intro x _ hx
        simp [hx]
      · simp
    simp only [avg, f, Finset.sum_sub_distrib, step, sub_self, zero_div]
  refine ⟨f, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, hV⟩ := hz
    intro h0
    have := congrFun h0 x
    simp [f, z, hx, hV] at this
  · intro a x
    have eq : a * x * a⁻¹ = 1 ↔ x = 1 := by
      rw [mul_inv_eq_one, mul_eq_left]
    simp only [f, z, c a x, eq]
  · intro x
    by_cases h : V x = 0
    · simp [ham, h, hmean]
    have hx : x ≠ 1 := fun he => h (he ▸ h1)
    simp only [ham, hmean]
    simp [f, z, hx, h]

end Plaquette

end
@[expose] public noncomputable section
namespace Plaquette
open Finset

variable {G : Type*} [Fintype G] [Group G]

/-- An exact gap with upper edge κ in the class-function sector.
The ground state is normalized to have mean one. Every nonzero class
eigenfunction below κ is a multiple of this state, and κ is attained. -/
def Gap (κ : ℝ) (V : G → ℝ) (s : ℝ) : Prop :=
  0 < s ∧
  (∃ ψ : G → ℝ, IsClass ψ ∧ (∀ x, 0 < ψ x) ∧ avg ψ = 1 ∧
    (∀ x, ham κ V ψ x = (κ - s) * ψ x) ∧
    ∀ (E : ℝ) (f : G → ℝ), f ≠ 0 → IsClass f →
      (∀ x, ham κ V f x = E * f x) → E < κ →
        E = κ - s ∧ ∀ x, f x = avg f * ψ x) ∧
  ∃ f : G → ℝ, f ≠ 0 ∧ IsClass f ∧ ∀ x, ham κ V f x = κ * f x

/-- The spectral parameter s is the distance of the ground level below κ. -/
def Root (κ : ℝ) (V : G → ℝ) (s : ℝ) : Prop :=
  0 < s ∧ (∑ x, κ / (s + V x)) = (Fintype.card G : ℝ)

variable {κ b s M : ℝ} {V W : G → ℝ}

omit [Fintype G] [Group G] in
private theorem positive_denom (hs : 0 < s) (hv : ∀ x, 0 ≤ V x) (x : G) :
    0 < s + V x := add_pos_of_pos_of_nonneg hs (hv x)

theorem root_exists (hk : 0 < κ) (hv : ∀ x, 0 ≤ V x) (h1 : V 1 = 0) :
    ∃ s : ℝ, Root κ V s ∧ κ / (Fintype.card G : ℝ) ≤ s ∧ s ≤ κ := by
  let N := (Fintype.card G : ℝ)
  have hn : 1 ≤ N := by unfold N; exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Fintype.card_pos (α := G)).ne')
  have hn0 : 0 < N := lt_of_lt_of_le zero_lt_one hn
  let a := κ / N
  have ha : 0 < a := div_pos hk hn0
  let F := fun z : ℝ => ∑ x, κ / (z + V x)
  have top : F κ ≤ N := by
    calc
      _ ≤ ∑ _x : G, (1 : ℝ) := by
        apply sum_le_sum
        intro x _
        exact (div_le_one (positive_denom hk hv x)).mpr (le_add_of_nonneg_right (hv x))
      _ = N := by simp [N]
  have bot : N ≤ F a := by
    have eq : N = κ / (a + V 1) := by
      rw [h1, add_zero]
      unfold a
      field_simp
    exact eq.le.trans (single_le_sum (f := fun x => κ / (a + V x))
      (fun x _ => (div_pos hk (positive_denom ha hv x)).le) (mem_univ 1))
  have hcont : ContinuousOn F (Set.Icc a κ) := by
    apply continuousOn_finsetSum
    intro x _
    exact continuousOn_const.div (continuousOn_id.add continuousOn_const)
      (fun z hz => (positive_denom (ha.trans_le hz.1) hv x).ne')
  obtain ⟨s, hs, r⟩ := intermediate_value_Icc' (div_le_self hk.le hn) hcont
    (show N ∈ Set.Icc (F κ) (F a) from ⟨top,bot⟩)
  exact ⟨s, ⟨ha.trans_le hs.1, r⟩, hs⟩

theorem root_unique (hk : 0 < κ) (hv : ∀ x, 0 ≤ V x) (hs : Root κ V s)
    (hb : Root κ V b) : s = b := by
  have rel (a d : ℝ) (h : Root κ V a) (k : Root κ V d) : a ≤ d := by
    by_contra! lt
    have hlt : (∑ x, κ / (a + V x)) < (∑ x, κ / (d + V x)) :=
      sum_lt_sum_of_nonempty univ_nonempty fun x _ =>
        div_lt_div_of_pos_left hk (positive_denom k.1 hv x) (add_lt_add_left lt _)
    exact (ne_of_lt hlt) (h.2.trans k.2.symm)
  exact le_antisymm (rel _ _ hs hb) (rel _ _ hb hs)

private theorem below_edge (hv : ∀ x, 0 ≤ V x) {E : ℝ} {f : G → ℝ}
    (ne : f ≠ 0) (eq : ∀ x, ham κ V f x = E * f x) (lt : E < κ) :
    Root κ V (κ - E) ∧ ∀ x, f x = avg f * (κ / (κ - E + V x)) := by
  have pos := sub_pos.mpr lt
  have expr (x : G) : f x = avg f * (κ / (κ - E + V x)) := by
    rw [← mul_div_assoc, eq_div_iff (positive_denom pos hv x).ne']
    have := eq x
    unfold ham at this
    linarith only [this]
  have nz : avg f ≠ 0 := by
    intro e
    apply ne
    funext x
    rw [expr x, e, zero_mul]
    rfl
  refine ⟨⟨pos, ?_⟩,expr⟩
  apply mul_left_cancel₀ nz
  rw [mul_sum, ← sum_congr rfl (fun x (_ : x ∈ univ) => expr x)]
  exact (div_mul_cancel₀ _ (by exact_mod_cast (Fintype.card_pos (α := G)).ne')).symm

theorem gap_root (hv : ∀ x, 0 ≤ V x) (h : Gap κ V s) : Root κ V s := by
  obtain ⟨hs, ⟨ψ, _, pos, _, eq, _⟩, _⟩ := h
  have ne : ψ ≠ 0 := by
    intro e
    exact (pos 1).ne' (congrFun e 1)
  simpa only [sub_sub_cancel] using (below_edge hv ne eq (sub_lt_self _ hs)).1

theorem gap_exists (hk : 0 < κ) (hv : ∀ x, 0 ≤ V x) (c : IsClass V)
    (h1 : V 1 = 0) (hz : ∃ x : G, x ≠ 1 ∧ V x = 0) :
    ∃ s : ℝ, Gap κ V s ∧ κ / (Fintype.card G : ℝ) ≤ s ∧ s ≤ κ := by
  obtain ⟨s,root,lo,hi⟩ := root_exists hk hv h1
  let ψ := fun x => κ / (s + V x)
  have hmean : avg ψ = 1 := by
    unfold avg ψ
    rw [root.2, div_self (by exact_mod_cast (Fintype.card_pos (α := G)).ne')]
  refine ⟨s, ⟨root.1, ⟨ψ, ?_, ?_, hmean, ?_, ?_⟩, edge_mode c h1 hz κ⟩, lo, hi⟩
  · intro a x
    simp only [ψ,c a x]
  · intro x
    exact div_pos hk (positive_denom root.1 hv x)
  · intro x
    have mul : (s + V x) * ψ x = κ := mul_div_cancel₀ _ (positive_denom root.1 hv x).ne'
    unfold ham
    rw [hmean]
    linarith only [mul]
  · intro E f ne _ eq lt
    obtain ⟨r,u⟩ := below_edge hv ne eq lt
    have he := root_unique hk hv r root
    rw [he] at u
    exact ⟨by linarith only [he],u⟩

/-- Exact increase of the gap, in units of a positive divided difference.
No restriction on the relative sizes of the potentials at individual sites. -/
theorem gap_identity (hk : 0 < κ) (hv : ∀ x, 0 ≤ V x) (hw : ∀ x, 0 ≤ W x)
    (gs : Gap κ V s) (gb : Gap κ W b) :
    (s-b) * (∑ x, 1 / ((b+V x)*(s+V x))) =
      (∑ x, (W x-V x) / (b+W x)^2) +
      ∑ x, (V x-W x)^2 / ((b+V x)*(b+W x)^2) := by
  have eq := (gap_root hv gs).2.trans (gap_root hw gb).2.symm
  have shift : (∑ x, 1/(s+V x)) = ∑ x, 1/(b+W x) := by
    apply mul_left_cancel₀ hk.ne'
    simp only [mul_sum, ← mul_div_assoc, mul_one]
    exact eq
  calc
    _ = (∑ x, 1/(b+V x)) - ∑ x, 1/(s+V x) := by
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      have d := positive_denom gb.1 hv x
      have e := positive_denom gs.1 hv x
      field_simp
      ring
    _ = _ := by
      rw [shift, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      have d := positive_denom gb.1 hv x
      have e := positive_denom gb.1 hw x
      field_simp
      ring

/-- The comparison is strict unless the two potentials agree everywhere.
The budget weights are proportional to the reference ground-state density. -/
theorem weighted_minimum (hk : 0 < κ) (hv : ∀ x, 0 ≤ V x) (hw : ∀ x, 0 ≤ W x)
    (gs : Gap κ V s) (gb : Gap κ W b)
    (budget : 0 ≤ ∑ x, (W x - V x) / (b + W x)^2) :
    b ≤ s ∧ (b = s ↔ V = W) := by
  have pos : 0 < ∑ x, 1 / ((b+V x)*(s+V x)) :=
    sum_pos (fun x _ => one_div_pos.mpr (mul_pos (positive_denom gb.1 hv x)
      (positive_denom gs.1 hv x))) univ_nonempty
  have den (x : G) : 0 < (b+V x)*(b+W x)^2 :=
    mul_pos (positive_denom gb.1 hv x) (pow_pos (positive_denom gb.1 hw x) _)
  have term (x : G) (_ : x ∈ univ) :
      0 ≤ (V x-W x)^2 / ((b+V x)*(b+W x)^2) := div_nonneg (sq_nonneg _) (den x).le
  have eq := gap_identity hk hv hw gs gb
  have nonneg := (add_nonneg budget (sum_nonneg term)).trans eq.ge
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left nonneg pos), ?_⟩
  constructor
  · intro h
    have zero : (∑ x, (V x-W x)^2 / ((b+V x)*(b+W x)^2)) = 0 := by
      rw [show s-b = 0 by rw [h, sub_self], zero_mul] at eq
      exact le_antisymm (by linarith only [eq,budget])
        (sum_nonneg term)
    funext x
    have hx := (sum_eq_zero_iff_of_nonneg term).mp zero x (mem_univ _)
    have hs := (div_eq_zero_iff.mp hx).resolve_right (den x).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  · rintro rfl
    exact root_unique hk hv (gap_root hv gb) (gap_root hv gs)

/-- Among all nonnegative class potentials with the indicated zeros and
bounded sum, the flat potential off the zero set uniquely minimizes the gap.
Every claimed edge is an attained eigenvalue. -/
theorem plateau_minimum (hk : 0 < κ) (hM : 0 < M)
    (cw : IsClass W) (h1 : W 1 = 0) (hz : ∃ x : G, x ≠ 1 ∧ W x = 0)
    (flat : ∀ x, W x = 0 ∨ W x = M) :
    ∃ b : ℝ, Gap κ W b ∧ κ / (Fintype.card G : ℝ) ≤ b ∧ b ≤ κ ∧
      ∀ V : G → ℝ, IsClass V → (∀ x, 0 ≤ V x) → (∀ x, W x = 0 → V x = 0) →
        (∑ x, V x) ≤ (∑ x, W x) →
        ∃ s : ℝ, Gap κ V s ∧ b ≤ s ∧ (b = s ↔ V = W) := by
  have hw (x : G) : 0 ≤ W x := by
    rcases flat x with e|e
    · exact e.ge
    · exact hM.le.trans e.ge
  obtain ⟨b,gb,lo,hi⟩ := gap_exists hk hw cw h1 hz
  refine ⟨b,gb,lo,hi,?_⟩
  intro V cv hv zeros sumle
  obtain ⟨y,hy,wy⟩ := hz
  obtain ⟨s,gs,_,_⟩ := gap_exists hk hv cv (zeros 1 h1) ⟨y,hy,zeros y wy⟩
  refine ⟨s,gs,weighted_minimum hk hv hw gs gb ?_⟩
  calc
    0 ≤ ((∑ x, W x) - (∑ x, V x)) / (b+M)^2 :=
      div_nonneg (sub_nonneg.mpr sumle) (sq_nonneg _)
    _ = _ := by
      rw [← sum_sub_distrib, div_eq_mul_inv, sum_mul]
      apply sum_congr rfl
      intro x _
      rw [← div_eq_mul_inv]
      rcases flat x with h|h
      · simp [zeros x h,h]
      · rw [h]

/-- Number of individual group elements at zero potential, including all
members of each zero conjugacy class. The cardinality is cast to ℝ for the polynomial test. -/
def zeroCount {X : Type*} [Fintype X] (U : X → ℝ) : ℝ :=
  ∑ x, if U x = 0 then (1 : ℝ) else 0

omit [Group G] in
private theorem counted (hM : 0 < M) (flat : ∀ x, W x = 0 ∨ W x = M)
    (hs : 0 < s) (κ : ℝ) :
    (∑ x, κ / (s + W x)) * (s*(s+M)) =
      (Fintype.card G : ℝ) * (κ*s) + zeroCount W * (κ*M) := by
  calc
    _ = ∑ x : G, (κ*s + (if W x = 0 then (1:ℝ) else 0) * (κ*M)) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro x _
      rcases flat x with h | h
      · rw [h, add_zero, ite_eq_left rfl]
        field_simp
      · rw [h, ite_eq_right hM.ne']
        have hp := add_pos hs hM
        field_simp
        ring
    _ = _ := by
      rw [sum_add_distrib, zeroCount, ← sum_mul (a := κ*M)]
      simp only [sum_const,card_univ,nsmul_eq_mul]

/-- The exact gap of the reference potential solves a scalar quadratic.
At M = κ this gives the square-root law for the fraction of zeros. -/
theorem gap_polynomial (hM : 0 < M) (flat : ∀ x, W x = 0 ∨ W x = M)
    (h : Gap κ W b) :
    (Fintype.card G : ℝ) * (b^2+(M-κ)*b) = κ*M*zeroCount W := by
  have hw (x : G) : 0 ≤ W x := by
    rcases flat x with e|e
    · exact e.ge
    · exact hM.le.trans e.ge
  have eq := counted hM flat h.1 κ
  rw [(gap_root hw h).2] at eq
  linarith only [eq]

omit [Group G] in
theorem count_test (hM : 0 < M) (flat : ∀ x, W x = 0 ∨ W x = M)
    (hs : 0 < s) (κ : ℝ) :
    (Fintype.card G : ℝ) ≤ (∑ x, κ / (s + W x)) ↔
      (Fintype.card G : ℝ) * (s^2+(M-κ)*s) ≤ κ*M*zeroCount W := by
  rw [← mul_le_mul_iff_left₀ (mul_pos hs (add_pos hs hM)), counted hM flat hs]
  constructor <;> intro e <;> linarith only [e]
end Plaquette
end

/-!
# Detecting subthreshold mass from positive-time observations

Physical energy is lattice energy divided by the lattice time step.
Each finite sum uses positive weights or zero weights and nonnegative energies.
No common bound on the time-zero sums is required. The statements concern
scalar spectral sums, with no hypothesis of a continuum field theory.
-/

@[expose] public section
noncomputable section
namespace YangMillsAudit.Transfer
open Finset Filter Topology Real

/-- One finite spectral sample. The number of modes can change with the cutoff. -/
structure Sample where
  modes : ℕ
  step : ℝ
  positive : 0 < step
  weight : Fin modes → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  energy : Fin modes → ℝ
  energy_nonneg : ∀ i, 0 ≤ energy i

/-- Excitation energy in physical units. -/
def rate (s : Sample) (i : Fin s.modes) : ℝ := s.energy i / s.step

/-- The correlator at integer time t. -/
def value (s : Sample) (t : ℕ) : ℝ :=
  ∑ i, s.weight i * exp (-(rate s i * t))

/-- Total spectral weight at physical energy at most r. -/
def mass (s : Sample) (r : ℝ) : ℝ :=
  ∑ i, if rate s i ≤ r then s.weight i else 0

theorem mass_nonneg (s : Sample) (r : ℝ) : 0 ≤ mass s r := by
  apply sum_nonneg
  intro i _
  split
  · exact s.nonneg i
  · exact le_rfl

/-- Low-energy weight forces a lower bound on every finite-time correlator. -/
theorem mass_bound (s : Sample) (r : ℝ) (t : ℕ) :
    mass s r ≤ value s t * exp (r * t) := by
  unfold value mass
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_assoc, ← exp_add]
  split
  next h =>
    apply le_mul_of_one_le_right (s.nonneg i)
    rw [one_le_exp_iff]
    linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg t)]
  next => exact mul_nonneg (s.nonneg i) (exp_pos _).le

/-- Separate the low modes as a possible error term. High modes are
measured against the correlator at the anchor time m. -/
theorem split_bound (s : Sample) (r : ℝ) (t m : ℕ) :
    value s (t + m) ≤ value s m * exp (-(r * t)) + mass s r := by
  unfold value mass
  rw [sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split
  next h =>
    have hr : 0 ≤ rate s i := div_nonneg (s.energy_nonneg i) s.positive.le
    apply le_add_of_nonneg_of_le
    · exact mul_nonneg (mul_nonneg (s.nonneg i) (exp_pos _).le) (exp_pos _).le
    exact mul_le_of_le_one_right (s.nonneg i)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr (Nat.cast_nonneg _))))
  next h =>
    rw [add_zero, mul_assoc, ← exp_add, Nat.cast_add]
    apply mul_le_mul_of_nonneg_left _ (s.nonneg i)
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge h) (Nat.cast_nonneg t : (0:ℝ) ≤ t)]

variable {s : ℕ → Sample} {C : ℕ → ℝ} {δ : ℝ}

/-- It suffices that the limits at a pair of positive observation times
exist to deduce the corresponding shifted bound from the mass limits. -/
theorem decay_of_escape
    (escape : ∀ r : ℝ, r < δ → Tendsto (fun n => mass (s n) r) atTop (𝓝 0))
    {t m : ℕ} {A B : ℝ}
    (early : Tendsto (fun n => value (s n) m) atTop (𝓝 A))
    (late : Tendsto (fun n => value (s n) (t + m)) atTop (𝓝 B)) :
    B ≤ A * exp (-(δ * t)) := by
  have bound (r : ℝ) (h : r < δ) : B ≤ A * exp (-(r * t)) := by
    have lim := (early.mul_const (exp (-(r * t)))).add (escape r h)
    rw [add_zero] at lim
    exact le_of_tendsto_of_tendsto' late lim fun n => split_bound (s n) r t m
  have lim : Tendsto (fun r : ℝ => A * exp (-(r * t))) (𝓝[<] δ)
      (𝓝 (A * exp (-(δ * t)))) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    exact (continuous_exp.continuousAt.tendsto.comp
      ((tendsto_id.mul_const (t : ℝ)).neg)).const_mul A
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with r hr using bound r hr

/-- An exponential envelope along any sequence of observation times
tending to infinity forces all strictly subthreshold weights to disappear.
No convergence is needed at times outside that sequence. -/
theorem escape_of_sparse {u : ℕ → ℕ} {B : ℝ}
    (hu : Tendsto u atTop atTop)
    (conv : ∀ k, Tendsto (fun n => value (s n) (u k)) atTop (𝓝 (C k)))
    (envelope : ∀ k, C k ≤ B * exp (-(δ * u k)))
    (r : ℝ) (hr : r < δ) :
    Tendsto (fun n => mass (s n) r) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (mass_nonneg (s n) r), ?_⟩
  intro ε hε
  have grow : Tendsto (fun k => (u k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hu
  have vanish := (tendsto_exp_atBot.comp
    (grow.const_mul_atTop_of_neg (sub_neg.mpr hr))).const_mul B
  rw [mul_zero] at vanish
  obtain ⟨k,hk⟩ := (vanish.eventually (gt_mem_nhds hε)).exists
  have small : C k * exp (r * u k) < ε := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (envelope k) (exp_pos _).le)
    rw [mul_assoc, ← exp_add, show -(δ * u k) + r * u k = (r-δ) * u k by ring]
    exact hk
  filter_upwards [((conv k).mul_const (exp (r * u k))).eventually (gt_mem_nhds small)]
    with n hn using (mass_bound (s n) r (u k)).trans_lt hn

/-- Exact test for exponential decay of a pointwise limit at strictly
positive integer times. No control of the total weight at time zero, no
fixed bound on the number of modes, and no hard spectral cutoff are needed. -/
theorem decay_iff_escape
    (conv : ∀ t : ℕ, 0 < t → Tendsto (fun n => value (s n) t) atTop (𝓝 (C t)))
    (δ : ℝ) :
    (∀ t : ℕ, C (t+1) ≤ C 1 * exp (-(δ * t))) ↔
      ∀ r : ℝ, r < δ → Tendsto (fun n => mass (s n) r) atTop (𝓝 0) := by
  constructor
  · intro h
    apply escape_of_sparse (u := fun k => k+1) (C := fun k => C (k+1))
      (B := C 1 * exp δ) (tendsto_add_atTop_nat 1) (fun k => conv _ (Nat.succ_pos k))
    intro k
    rw [mul_assoc, ← exp_add, Nat.cast_add, Nat.cast_one,
      show δ + -(δ * ((k:ℝ) + 1)) = -(δ * k) by ring]
    exact h k
  · intro h t
    exact decay_of_escape h (conv 1 Nat.zero_lt_one) (conv _ (Nat.succ_pos t))

/-- The test also holds on any diverging schedule of observation times.
The limiting correlator is only required to exist at the sampled times,
which need neither be consecutive nor be given in increasing order. -/
theorem sparse_iff_escape {u : ℕ → ℕ}
    (hu : Tendsto u atTop atTop)
    (conv : ∀ k, Tendsto (fun n => value (s n) (u k)) atTop (𝓝 (C k)))
    (δ : ℝ) :
    (∃ B : ℝ, ∀ k, C k ≤ B * exp (-(δ * u k))) ↔
      ∀ r : ℝ, r < δ → Tendsto (fun n => mass (s n) r) atTop (𝓝 0) := by
  classical
  constructor
  · rintro ⟨_, h⟩
    exact escape_of_sparse hu conv h
  intro h
  have hit : ∃ t : ℕ, ∃ k : ℕ, u k = t := ⟨u 0, 0, rfl⟩
  obtain ⟨j, hj⟩ := Nat.find_spec hit
  refine ⟨C j * exp (δ * u j), ?_⟩
  intro k
  have lo : u j ≤ u k := hj.le.trans (Nat.find_min' hit ⟨k, rfl⟩)
  have late : Tendsto (fun n => value (s n) (u k - u j + u j)) atTop (𝓝 (C k)) := by
    rw [Nat.sub_add_cancel lo]
    exact conv k
  have bound := decay_of_escape h (conv j) late
  rw [Nat.cast_sub lo] at bound
  rw [mul_assoc, ← exp_add, show δ * u j + -(δ * u k) = -(δ * ((u k : ℝ) - u j)) by ring]
  exact bound

/-! ## A vanishing mode can defeat any prescribed schedule -/

/-- A principal mode at δ and a lower one at δ/2. Their weights are
one and exp(−δ T(n)/4), respectively. The step tends to zero. -/
private def delaySample (δ : ℝ) (hδ : 0 < δ) (T : ℕ → ℕ) (n : ℕ) : Sample where
  modes := 2
  step := 1 / ((n : ℝ) + 1)
  positive := one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)
  weight i := if i = 0 then 1 else exp (-(δ / 4 * T n))
  nonneg i := by split <;> [exact zero_le_one; exact (exp_pos _).le]
  energy i := (if i = 0 then δ else δ / 2) * (1 / ((n : ℝ) + 1))
  energy_nonneg i := by
    apply mul_nonneg
    · split <;> [exact hδ.le; exact (half_pos hδ).le]
    · exact one_div_nonneg.mpr (add_nonneg (Nat.cast_nonneg _) zero_le_one)

private theorem delay_rate (δ : ℝ) (hδ : 0 < δ) (T : ℕ → ℕ) (n : ℕ) (i : Fin 2) :
    rate (delaySample δ hδ T n) i = if i = 0 then δ else δ / 2 := by
  exact mul_div_cancel_right₀ _ (delaySample δ hδ T n).positive.ne'

private theorem delay_value (δ : ℝ) (hδ : 0 < δ) (T : ℕ → ℕ) (n t : ℕ) :
    value (delaySample δ hδ T n) t =
      exp (-(δ * t)) + exp (-(δ / 4 * T n)) * exp (-(δ / 2 * t)) := by
  unfold value
  change (∑ i : Fin 2, (delaySample δ hδ T n).weight i *
    exp (-(rate (delaySample δ hδ T n) i * t))) = _
  rw [Fin.sum_univ_two, delay_rate, delay_rate]
  simp [delaySample]

/-- For every diverging schedule fixed in advance, two strictly positive
modes can have the claimed fixed-time limit yet diverge after rescaling
along that schedule. In particular a failing prescribed schedule alone
does not refute the limiting decay bound. -/
theorem prescribed_schedule_obstruction (δ : ℝ) (hδ : 0 < δ)
    (T : ℕ → ℕ) (hT : Tendsto T atTop atTop) :
    ∃ s : ℕ → Sample,
      (∀ n, (s n).modes = 2) ∧
      Tendsto (fun n => (s n).step) atTop (𝓝 0) ∧
      (∀ n i, 0 < (s n).weight i ∧ 0 < rate (s n) i) ∧
      (∀ n, ∃ i, rate (s n) i = δ ∧ (s n).weight i = 1) ∧
      (∀ n, ∃ i, rate (s n) i = δ / 2 ∧ (s n).weight i = exp (-(δ / 4 * T n))) ∧
      (∀ t : ℕ, Tendsto (fun n => value (s n) t) atTop (𝓝 (exp (-(δ * t))))) ∧
      Tendsto (fun n => value (s n) (T n + 1) * exp (δ * T n)) atTop atTop := by
  have grow : Tendsto (fun n => δ / 4 * (T n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hT).const_mul_atTop (by linarith)
  refine ⟨delaySample δ hδ T, fun _ => rfl,
    tendsto_one_div_add_atTop_nhds_zero_nat, ?_, ?_, ?_, ?_, ?_⟩
  · intro n i
    change Fin 2 at i
    constructor
    · change 0 < (if i = 0 then 1 else exp (-(δ / 4 * T n)))
      split <;> [exact one_pos; exact exp_pos _]
    · rw [delay_rate]
      split <;> [exact hδ; exact half_pos hδ]
  · intro n
    refine ⟨(0 : Fin 2), ?_, rfl⟩
    rw [delay_rate, ite_eq_left rfl]
  · intro n
    refine ⟨(1 : Fin 2), ?_, rfl⟩
    rw [delay_rate, ite_eq_right (by decide)]
  · intro t
    have vanishes : Tendsto (fun n => exp (-(δ / 4 * T n))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp grow)
    simp_rw [delay_value]
    simpa only [zero_mul, add_zero] using
      (vanishes.mul_const (exp (-(δ / 2 * t)))).const_add (exp (-(δ * t)))
  · have tail : Tendsto (fun n => exp (δ / 4 * T n + -(δ / 2))) atTop atTop :=
      tendsto_exp_atTop.comp (grow.atTop_add tendsto_const_nhds)
    refine tendsto_atTop_mono (fun n => ?_) tail
    rw [delay_value, add_mul]
    apply le_add_of_nonneg_of_le (mul_nonneg (exp_pos _).le (exp_pos _).le)
    rw [← exp_add, ← exp_add, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (congrArg exp (by ring))

end YangMillsAudit.Transfer


namespace YangMillsAudit.Transfer
open Filter Topology Real

/-- Pick a common nondecreasing time scale slowly enough to respect all
eventual bounds. The test at a given index must hold on its entire tail. -/
private theorem tail_schedule (P : ℕ → ℕ → Prop)
    (h : ∀ k, ∀ᶠ n in atTop, P n k)
    {cap : ℕ → ℕ} (hcap : Tendsto cap atTop atTop) :
    ∃ T : ℕ → ℕ, Monotone T ∧ Tendsto T atTop atTop ∧
      (∀ n, T n ≤ cap n) ∧ ∀ᶠ n in atTop, P n (T n) := by
  classical
  let good (n k : ℕ) := ∀ m, n ≤ m → k ≤ cap m ∧ P m k
  let T (n : ℕ) := Nat.findGreatest (good n) n
  have mono : Monotone T := by
    intro n m hnm
    apply Nat.findGreatest_mono _ hnm
    exact fun k hk j hj => hk j (hnm.trans hj)
  have ready (k : ℕ) : ∀ᶠ n in atTop, k ≤ n ∧ good n k := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((hcap.eventually (eventually_ge_atTop k)).and (h k))
    filter_upwards [eventually_ge_atTop k, eventually_ge_atTop N] with n hkn hNn
    exact ⟨hkn, fun m hnm => hN m (hNn.trans hnm)⟩
  refine ⟨T, mono, tendsto_atTop.mpr ?_, ?_, ?_⟩
  · intro k
    filter_upwards [ready k] with n hn
    exact Nat.le_findGreatest hn.1 hn.2
  · intro n
    by_cases hex : ∃ k ≤ n, good n k
    · obtain ⟨k,hkn,hk⟩ := hex
      exact (Nat.findGreatest_spec hkn hk n le_rfl).1
    · have hzero : T n = 0 := by
        unfold T
        exact Nat.findGreatest_eq_zero_iff.mpr fun k _ hk hP => hex ⟨k,hk,hP⟩
      rw [hzero]
      exact Nat.zero_le _
  · filter_upwards [ready 0] with n hn
    exact (Nat.findGreatest_spec hn.1 hn.2 n le_rfl).2

variable {S : ℕ → ℕ → Sample} {L : ℕ → ℕ → ℝ} {δ : ℝ}

/-- One schedule suffices for a countable family, even with an arbitrary
diverging time cap and positive tolerances allowed to shrink with time.
The same index n selects the cutoff in every probe. -/
theorem common_schedule
    (conv : ∀ p t : ℕ, 0 < t → Tendsto (fun n => value (S p n) t) atTop (𝓝 (L p t)))
    (bound : ∀ p t : ℕ, L p (t+1) ≤ L p 1 * exp (-(δ * t)))
    {cap : ℕ → ℕ} (hcap : Tendsto cap atTop atTop)
    (slack : ℕ → ℕ → ℝ) (pos : ∀ p t, 0 < slack p t) :
    ∃ T : ℕ → ℕ, Monotone T ∧ Tendsto T atTop atTop ∧
      (∀ n, T n ≤ cap n) ∧ ∀ᶠ n in atTop, ∀ p ≤ T n,
        value (S p n) (T n + 1) * exp (δ * T n) ≤ L p 1 + slack p (T n) := by
  apply tail_schedule (fun n k => ∀ p ≤ k,
    value (S p n) (k + 1) * exp (δ * k) ≤ L p 1 + slack p k) _ hcap
  intro k
  apply (Set.finite_Iic k).eventually_all.mpr
  intro p _
  have small : L p (k+1) * exp (δ * k) < L p 1 + slack p k := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (bound p k) (exp_pos _).le)
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    exact lt_add_of_pos_right _ (pos p k)
  exact (((conv p (k+1) (Nat.succ_pos k)).mul_const (exp (δ * k))).eventually
    (gt_mem_nhds small)).mono fun _ hn => le_of_lt hn

/-- A single late-time reading per cutoff can exclude every fixed
subthreshold band, even without any convergence of fixed-time readings. -/
theorem escape_of_schedule {s : ℕ → Sample} {T : ℕ → ℕ} {B : ℝ}
    (hT : Tendsto T atTop atTop)
    (hb : ∀ᶠ n in atTop, value (s n) (T n + 1) * exp (δ * T n) ≤ B)
    (r : ℝ) (hr : r < δ) :
    Tendsto (fun n => mass (s n) r) atTop (𝓝 0) := by
  have grow : Tendsto (fun n => (T n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hT
  have vanish := (tendsto_exp_atBot.comp
    (grow.const_mul_atTop_of_neg (sub_neg.mpr hr))).const_mul (B * exp r)
  rw [mul_zero] at vanish
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds vanish
    (Eventually.of_forall fun n => mass_nonneg (s n) r) ?_
  filter_upwards [hb] with n hn
  apply (mass_bound (s n) r (T n + 1)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hn (exp_pos r).le) (exp_pos _).le)
  simp only [Nat.cast_add, Nat.cast_one, mul_assoc, ← exp_add]
  exact le_of_eq (by congr 2; ring)

/-- A decay bound on every limiting probe is equivalent to a bound at
one common moving observation time per cutoff. The constants may vary
with the probe. No rate of convergence in the cutoff is assumed. -/
theorem decay_iff_common_schedule
    (conv : ∀ p t : ℕ, 0 < t → Tendsto (fun n => value (S p n) t) atTop (𝓝 (L p t)))
    (δ : ℝ) :
    (∀ p t : ℕ, L p (t+1) ≤ L p 1 * exp (-(δ * t))) ↔
      ∃ T : ℕ → ℕ, Tendsto T atTop atTop ∧ ∀ p, ∃ B : ℝ, ∀ᶠ n in atTop,
        value (S p n) (T n + 1) * exp (δ * T n) ≤ B := by
  constructor
  · intro h
    obtain ⟨T,_,hT,_,hb⟩ := common_schedule conv h (cap := id)
      tendsto_id (fun _ _ => 1) (fun _ _ => zero_lt_one)
    refine ⟨T,hT,fun p => ⟨L p 1 + 1, ?_⟩⟩
    filter_upwards [hb,hT.eventually (eventually_ge_atTop p)] with n hn hp
    exact hn p hp
  · rintro ⟨T,hT,h⟩ p
    obtain ⟨B,hB⟩ := h p
    exact (decay_iff_escape (conv p) δ).mpr (escape_of_schedule hT hB)

end YangMillsAudit.Transfer
end
end

/-!
# From one plaquette to all convergent spectral observations

The criterion allows the group, potential budget, rate and lattice time step
to vary independently. We quantify over every sequence of cutoffs going to
infinity. This prevents a sequence of low modes disappearing merely because
the original full sequence does not converge.
-/

@[expose] public noncomputable section
namespace Plaquette
open Filter Topology Real Finset YangMillsAudit.Transfer

variable {G : Type*} [Group G] [Fintype G]

/-- A two-valued reference potential. At least two conjugacy classes have
zero potential, one being the identity. The entire group may be at zero. -/
def Plateau (W : G → ℝ) (M : ℝ) : Prop :=
  IsClass W ∧ W 1 = 0 ∧ (∃ x : G, x ≠ 1 ∧ W x = 0) ∧
  0 < M ∧ ∀ x, W x = 0 ∨ W x = M

/-- A nonnegative class potential with the required zeros and total budget. -/
def Allowed (W V : G → ℝ) : Prop :=
  IsClass V ∧ (∀ x, 0 ≤ V x) ∧ (∀ x, W x = 0 → V x = 0) ∧
    (∑ x, V x) ≤ ∑ x, W x

/-- A real eigenlevel of the reduced Hamiltonian on class functions. -/
def Level (κ : ℝ) (V : G → ℝ) (E : ℝ) : Prop :=
  ∃ f : G → ℝ, f ≠ 0 ∧ IsClass f ∧ ∀ x, ham κ V f x = E * f x

/-- All lines of this sample are positive excitations above one actual
least eigenlevel of a single allowed potential. The nonnegative weights
are unrestricted, including the possibility of a single line. -/
def Compatible (κ a : ℝ) (W : G → ℝ) (S : Sample) : Prop :=
  S.step = a ∧ ∃ (V : G → ℝ) (E : ℝ), Allowed W V ∧ Level κ V E ∧
    (∀ F, Level κ V F → E ≤ F) ∧
    ∀ i, 0 < S.energy i ∧ Level κ V (E + S.energy i)

variable {κ a b q M : ℝ} {V W : G → ℝ}

omit [Fintype G] in
private theorem Plateau.nn (h : Plateau W M) (x : G) : 0 ≤ W x := by
  obtain ⟨_,_,_,hm,flat⟩ := h
  rcases flat x with hx | hx
  · exact hx.ge
  · exact hm.le.trans hx.ge

private theorem Gap.levels (h : Gap κ V b) :
    Level κ V (κ-b) ∧ ∀ E, Level κ V E → E = κ-b ∨ κ ≤ E := by
  obtain ⟨_,⟨ψ,c,p,_,he,low⟩,_⟩ := h
  have ne : ψ ≠ 0 := fun e => (p 1).ne' (congrFun e 1)
  refine ⟨⟨ψ,ne,c,he⟩, ?_⟩
  rintro E ⟨f,n,hc,eq⟩
  exact (lt_or_ge E κ).imp_left fun hl => (low E f n hc eq hl).1

private theorem Gap.least (h : Gap κ V b) (E : ℝ) (he : Level κ V E) : κ-b ≤ E := by
  rcases h.levels.2 E he with rfl|e
  · exact le_rfl
  · exact (sub_le_self _ h.1.le).trans e

private theorem threshold (hk : 0 < κ) (hw : ∀ x, 0 ≤ W x)
    (h : Gap κ W b) (hq : 0 < q) :
    (Fintype.card G : ℝ) ≤ (∑ x, κ / (q + W x)) ↔ q ≤ b := by
  rw [← (gap_root hw h).2]
  constructor
  · intro he
    by_contra! lt
    exact not_lt_of_ge he (sum_lt_sum_of_nonempty univ_nonempty fun x _ =>
      div_lt_div_of_pos_left hk (add_pos_of_pos_of_nonneg h.1 (hw x))
        (add_lt_add_left lt _))
  · intro le
    exact sum_le_sum fun x _ => div_le_div_of_nonneg_left hk.le
      (add_pos_of_pos_of_nonneg hq (hw x)) (add_le_add_left le _)

private theorem minimum_witness (hk : 0 < κ) (hw : Plateau W M) :
    ∃ b, Gap κ W b ∧ ∀ (a : ℝ) (S : Sample), Compatible κ a W S → ∀ i, b ≤ S.energy i := by
  obtain ⟨cw,one,zero,hM,flat⟩ := hw
  obtain ⟨b,hb,_,_,best⟩ := plateau_minimum hk hM cw one zero flat
  refine ⟨b,hb,?_⟩
  rintro _ S ⟨_,V,E,⟨cv,hv,zeros,budget⟩,hE,least,modes⟩ i
  obtain ⟨s,gs,le,_⟩ := best V cv hv zeros budget
  have he := le_antisymm (least _ gs.levels.1) (gs.least _ hE)
  rcases gs.levels.2 _ (modes i).2 with eq | hi
  · linarith only [he,eq,(modes i).1]
  · linarith only [he,hi,le]

private def line (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : Sample where
  modes := 1
  step := a
  positive := ha
  weight _ := 1
  nonneg _ := zero_le_one
  energy _ := b
  energy_nonneg _ := hb.le

private theorem line_admissible (hw : Plateau W M) (ha : 0 < a) (h : Gap κ W b) :
    Compatible κ a W (line a b ha h.1) := by
  refine ⟨rfl,W,κ-b,⟨hw.1,hw.nn,fun _ => id,le_rfl⟩,h.levels.1,h.least,?_⟩
  intro i
  refine ⟨h.1,?_⟩
  change Level κ W (κ - b + b)
  rw [sub_add_cancel]
  exact h.2.2

private theorem line_value (ha : 0 < a) (hb : 0 < b) (t : ℕ) :
    value (line a b ha hb) t = exp (-(b/a*t)) := by
  unfold value
  change (∑ _i : Fin 1, (1:ℝ) * exp (-(b / a * (t:ℝ)))) = _
  simp

/-- The scalar budget test is necessary and sufficient for the stated
decay of every convergent positive-time probe along every diverging
cutoff path. No continuum Hamiltonian is presupposed. -/
theorem uniform_probe_criterion
    {K : ℕ → Type} [∀ n, Group (K n)] [∀ n, Fintype (K n)]
    (W : ∀ n, K n → ℝ) (κ a M : ℕ → ℝ)
    (hw : ∀ n, Plateau (W n) (M n)) (hk : ∀ n, 0 < κ n) (ha : ∀ n, 0 < a n)
    (δ : ℝ) (hδ : 0 < δ) :
    (∀ r : ℝ, 0 < r → r < δ → ∀ᶠ n in atTop,
      (Fintype.card (K n) : ℝ) * ((a n*r)^2+(M n-κ n)*(a n*r)) ≤
        κ n*M n*zeroCount (W n)) ↔
    ∀ (u : ℕ → ℕ), Tendsto u atTop atTop →
      ∀ (S : ℕ → Sample), (∀ n, Compatible (κ (u n)) (a (u n)) (W (u n)) (S n)) →
        ∀ C : ℕ → ℝ, (∀ t : ℕ, 0 < t → Tendsto (fun n => value (S n) t) atTop (𝓝 (C t))) →
          ∀ t : ℕ, C (t+1) ≤ C 1 * exp (-(δ*t)) := by
  choose b gb bound using fun n => minimum_witness (hk n) (hw n)
  have test (n : ℕ) (r : ℝ) (hr : 0 < r) :
      (Fintype.card (K n) : ℝ) * ((a n*r)^2+(M n-κ n)*(a n*r)) ≤
        κ n*M n*zeroCount (W n) ↔ r ≤ b n / a n := by
    rw [← count_test (hw n).2.2.2.1 (hw n).2.2.2.2 (mul_pos (ha n) hr)]
    rw [threshold (hk n) (hw n).nn (gb n) (mul_pos (ha n) hr), le_div_iff₀ (ha n),mul_comm]
  constructor
  · intro h u hu S comp C conv
    apply (decay_iff_escape conv δ).mpr
    intro r hr
    obtain ⟨z,hz,lt⟩ := exists_between (max_lt hr hδ)
    obtain ⟨rz,zpos⟩ := max_lt_iff.mp hz
    apply tendsto_const_nhds.congr'
    filter_upwards [hu.eventually (h z zpos lt)] with n hn
    symm
    apply sum_eq_zero
    intro i _
    have le := ((test (u n) z zpos).mp hn).trans
      (div_le_div_of_nonneg_right (bound (u n) _ _ (comp n) i) (ha _).le)
    have bad : ¬ rate (S n) i ≤ r := by
      unfold rate
      rw [(comp n).1]
      exact not_le.mpr (rz.trans_le le)
    exact ite_eq_right bad
  · intro all r hr hrd
    by_contra no
    choose u hu fail using frequently_atTop.mp (not_eventually.mp no)
    have diverge : Tendsto u atTop atTop := tendsto_atTop_mono hu tendsto_id
    have within (n : ℕ) : b (u n) / a (u n) ∈ Set.Icc 0 r :=
      ⟨(div_pos (gb _).1 (ha _)).le, (lt_of_not_ge
        (fun h => fail n ((test (u n) r hr).mpr h))).le⟩
    obtain ⟨e,he,v,hv,lim⟩ := isCompact_Icc.tendsto_subseq within
    let S := fun n => line (a (u (v n))) (b (u (v n))) (ha _) (gb _).1
    have conv (t : ℕ) (_ : 0 < t) :
        Tendsto (fun n => value (S n) t) atTop (𝓝 (exp (-(e*t)))) := by
      simp only [S, line_value]
      exact (lim.mul_const (t : ℝ)).neg.rexp
    have hit := all (u ∘ v) (diverge.comp hv.tendsto_atTop) S
      (fun n => line_admissible (hw _) (ha _) (gb _)) _ conv 1
    rw [← exp_add,exp_le_exp] at hit
    norm_num at hit
    linarith only [hit,he.2,hrd]

end Plaquette
end

/-!
# Two scaling regimes for finite plaquettes

At index n put j = n+1. Take a fixed nontrivial finite group K and a
cyclic factor of order j^(2p). The potential is zero on the first factor
and one elsewhere. At total refresh rate one, the exact gap is j^(-p).
With spacing j^(-1), the physical gap stays one for p=1 and tends to zero
for p=2. The construction allows noncommutative K.
-/

@[expose] public noncomputable section
namespace Plaquette.Scaling
open Filter Topology

/-- Cyclic group of order (n+1)^d, in multiplicative notation. -/
abbrev Cyclic (n d : ℕ) := Multiplicative (Fin ((n+1)^d))

variable (K : Type*) (n d : ℕ)

/-- Unit potential away from K × {1}. -/
def potential (x : K × Cyclic n d) : ℝ := if x.2 = 1 then 0 else 1

theorem count [Fintype K] : zeroCount (potential K n d) = Fintype.card K := by
  rw [zeroCount, Fintype.sum_prod_type]
  simp [potential]

variable [Group K] [Nontrivial K]

theorem reference : Plateau (potential K n d) 1 := by
  obtain ⟨k,hk⟩ := exists_ne (1 : K)
  refine ⟨?_, ?_, ⟨(k,1), fun h => hk (congrArg Prod.fst h), ?_⟩, one_pos, ?_⟩
  · intro a x
    simp [potential]
  · simp [potential]
  · simp [potential]
  · intro x
    unfold potential
    split <;> simp

variable [Fintype K]

/-- Exact gap for a cyclic factor of any even power size. -/
theorem even_gap (p : ℕ) :
    Gap 1 (potential K n (2*p)) (1 / ((n : ℝ)+1)^p) := by
  obtain ⟨c,u,z,h,f⟩ := reference K n (2*p)
  obtain ⟨b,g,-,-,-⟩ := plateau_minimum one_pos h c u z f
  have e := gap_polynomial h f g
  rw [count, Fintype.card_prod, Fintype.card_multiplicative, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, mul_comm 2 p, pow_mul] at e
  have k : 0 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  have j : 0 < ((n : ℝ)+1)^p := pow_pos (by positivity) _
  have y : ((n : ℝ)+1)^p * b = 1 := by
    have r : (((n : ℝ)+1)^p * b)^2 = 1 := by
      apply mul_left_cancel₀ k.ne'
      linarith only [e]
    nlinarith only [r, mul_pos j g.1]
  rwa [← show b = 1 / ((n : ℝ)+1)^p by rw [eq_div_iff j.ne', mul_comm]; exact y]

/-- At spacing 1/(n+1), the two exact gaps in physical units differ
even though both gaps in lattice units tend to zero. -/
theorem scaled_gaps :
    (∃ b, Gap 1 (potential K n 2) b ∧ b / (1 / ((n : ℝ)+1)) = 1) ∧
    (∃ b, Gap 1 (potential K n 4) b ∧ b / (1 / ((n : ℝ)+1)) = 1 / ((n : ℝ)+1)) := by
  have j : 0 < (n : ℝ)+1 := by positivity
  exact ⟨⟨_,even_gap K n 1, by field_simp⟩, ⟨_,even_gap K n 2, by field_simp⟩⟩

/-- The second family has a positive gap at every cutoff, but the
physical gaps converge to zero. -/
theorem collapse :
    ∃ b : ℕ → ℝ, (∀ m, Gap 1 (potential K m 4) (b m)) ∧
      Tendsto (fun m => b m / (1 / ((m : ℝ)+1))) atTop (𝓝 0) := by
  choose b h eq using fun m => (scaled_gaps K m).2
  exact ⟨b, h, by simp_rw [eq]; exact tendsto_one_div_add_atTop_nhds_zero_nat⟩

end Plaquette.Scaling
end

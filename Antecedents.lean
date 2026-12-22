module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# From the original mock audit to explicit gap hypotheses

The ten original statements retain the notation and meaning of the
December 6 audit. The extra statements concern physical units.
-/
noncomputable section
namespace YangMillsAudit

-- The finite-volume claim in the 2024 manuscripts.
def gap (E0 E1 : ℝ) : ℝ := E1 - E0

theorem finite_gap_of_strict_order (E0 E1 : ℝ) (h : E0 < E1) :
    0 < gap E0 E1 := by
  unfold gap
  linarith

-- The valid inference from a trial-state upper bound for the ground energy
-- and a genuine lower bound for the first non-vacuum energy.
theorem gap_of_separated_bounds (E0 E1 U L : ℝ)
    (h0 : E0 ≤ U) (h1 : L ≤ E1) (hsep : U < L) :
    0 < gap E0 E1 := by
  unfold gap
  linarith

theorem quantified_gap_of_bounds (E0 E1 U L δ : ℝ)
    (h0 : E0 ≤ U) (h1 : L ≤ E1) (hsep : δ ≤ L - U) :
    δ ≤ gap E0 E1 := by
  unfold gap
  linarith

-- Counterexample: global interval bounds on both eigenvalues do not imply
-- a uniform gap, even for 2 x 2 diagonal Hermitian matrices diag(0, ε/2).
theorem common_interval_no_uniform_gap (δ : ℝ) (hδ : 0 < δ) :
    ∃ E0 E1 : ℝ, 0 ≤ E0 ∧ E0 < E1 ∧ E1 ≤ 1 ∧ gap E0 E1 < δ := by
  refine ⟨0, min (δ / 2) 1, le_rfl, ?_, min_le_right _ _, ?_⟩
  · exact lt_min (by linarith) (by norm_num)
  · unfold gap
    have h := min_le_left (δ / 2) (1 : ℝ)
    linarith

-- Uniform gap along both cutoff parameters, in physical energy units.
-- n labels a sequence of spacings; v labels volume. These are abstract indices.
def UniformGap (E0 E1 : ℕ → ℕ → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ n v, δ ≤ gap (E0 n v) (E1 n v)

theorem uniform_gap_from_certificates (E0 E1 U L : ℕ → ℕ → ℝ)
    (δ : ℝ) (hδ : 0 < δ)
    (h0 : ∀ n v, E0 n v ≤ U n v)
    (h1 : ∀ n v, L n v ≤ E1 n v)
    (hsep : ∀ n v, δ ≤ L n v - U n v) : UniformGap E0 E1 := by
  refine ⟨δ, hδ, ?_⟩
  intro n v
  exact quantified_gap_of_bounds _ _ _ _ _ (h0 n v) (h1 n v) (hsep n v)

-- The claimed C/a bound would imply a uniform lower bound on a ≤ 1,
-- if C were independent of spacing, running coupling and volume.
-- It is NOT derived from the 2024 manuscript.
theorem conditional_cutoff_bound (a C Δ : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1) (hC : 0 < C)
    (hbound : C / a ≤ Δ) : C ≤ Δ := by
  have hprod : C * a ≤ C := by nlinarith
  have hle : C ≤ C / a := (le_div_iff₀ ha).2 hprod
  exact le_trans hle hbound

-- If a dimensionless gap is a times a physical gap, a finite positive
-- physical lower bound needs dimensionless gap ≥ a * δ, not necessarily C.
theorem physical_gap_from_dimensionless (a d δ : ℝ) (ha : 0 < a)
    (h : a * δ ≤ d) : δ ≤ d / a := by
  apply (le_div_iff₀ ha).2
  simpa [mul_comm] using h

-- Finite positivity at every cutoff does not establish uniform positivity.
-- A positive gap parameterized by an arbitrarily small positive real cutoff.
theorem cutoff_positive_not_uniform :
    (∀ a : ℝ, 0 < a → 0 < gap 0 a) ∧
    ¬ (∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ, 0 < a → δ ≤ gap 0 a) := by
  constructor
  · intro a ha
    simpa [gap] using ha
  · rintro ⟨δ, hδ, h⟩
    have hsmall := h (δ / 2) (by linarith)
    unfold gap at hsmall
    linarith

-- Explicit bridge obligation to a continuum theory, expressed here only at
-- the level of excitation energies. An actual OS reconstruction / spectral
-- convergence theorem must supply this hypothesis, not assume it silently.
def ContinuumGap (excitation : ℝ → Prop) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ E : ℝ, excitation E → δ ≤ E

theorem conditional_continuum_gap (E0 E1 : ℕ → ℕ → ℝ)
    (excitation : ℝ → Prop)
    (h : UniformGap E0 E1)
    (transfer : ∀ δ : ℝ, (∀ n v, δ ≤ gap (E0 n v) (E1 n v)) →
       ∀ E : ℝ, excitation E → δ ≤ E) : ContinuumGap excitation := by
  obtain ⟨δ, hδ, huniform⟩ := h
  exact ⟨δ, hδ, transfer δ huniform⟩

-- The whole conditional chain, with the missing assumptions visible.
theorem conditional_mass_gap (E0 E1 U L : ℕ → ℕ → ℝ)
    (excitation : ℝ → Prop) (δ : ℝ) (hδ : 0 < δ)
    (groundUpper : ∀ n v, E0 n v ≤ U n v)
    (excitedLower : ∀ n v, L n v ≤ E1 n v)
    (uniformSeparation : ∀ n v, δ ≤ L n v - U n v)
    (continuumTransfer : ∀ d : ℝ,
       (∀ n v, d ≤ gap (E0 n v) (E1 n v)) →
       ∀ E : ℝ, excitation E → d ≤ E) : ContinuumGap excitation := by
  exact conditional_continuum_gap E0 E1 excitation
    (uniform_gap_from_certificates E0 E1 U L δ hδ
      groundUpper excitedLower uniformSeparation) continuumTransfer


/-- A fixed C/a bound in physical units forces escape above every
finite threshold as a tends to zero, regardless of the volume choices. -/
theorem cutoff_diverges {a D : ℕ → ℝ} {C : ℝ} (hp : 0 < C)
    (pos : ∀ n, 0 < a n) (lim : Filter.Tendsto a Filter.atTop (nhds 0))
    (bound : ∀ n, C / a n ≤ D n) :
    Filter.Tendsto D Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_mono bound
  have ha : Filter.Tendsto a Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨lim, Filter.Eventually.of_forall pos⟩
  simpa only [div_eq_mul_inv, Function.comp_def] using
    (tendsto_inv_nhdsGT_zero.comp ha).const_mul_atTop hp

/-- In particular a convergent finite physical gap excludes this
specific scale-independent lower bound. -/
theorem finite_excludes_cutoff {a D : ℕ → ℝ} {C E : ℝ} (hp : 0 < C)
    (pos : ∀ n, 0 < a n) (lim : Filter.Tendsto a Filter.atTop (nhds 0))
    (finite : Filter.Tendsto D Filter.atTop (nhds E)) :
    ¬ ∀ n, C / a n ≤ D n := by
  intro h
  obtain ⟨n, hn, hm⟩ := (((cutoff_diverges hp pos lim h).eventually
      (Filter.eventually_ge_atTop (E+1))).and
        (finite.eventually (gt_mem_nhds (lt_add_one E)))).exists
  exact not_lt_of_ge hn hm

end YangMillsAudit
end

/-!
# A finite matrix certificate for a lower bound on the second energy

Real symmetric Hamiltonian in an orthonormal basis, expressed by diagonal d
and interaction R. The diagonal of R may be nonzero. A chosen coordinate o
can be a trial direction with arbitrary couplings to the other states. We
prove the certificate on its coordinate hyperplane and eliminate that
coordinate in the span of two orthogonal eigenvectors.

This is finite linear algebra. No claim that a particular discretization
has such weights, or that the lower bound survives a field theory limit.
-/
noncomputable section
namespace YangMillsAudit.Spectral
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def act (d : ι → ℝ) (R : ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  d i * x i + ∑ j, R i j * x j

def dot (x y : ι → ℝ) : ℝ := ∑ i, x i * y i

def cut (o : ι) (R : ι → ι → ℝ) (i j : ι) : ℝ :=
  if i = o ∨ j = o then 0 else R i j

def cost (o : ι) (R : ι → ι → ℝ) (w : ι → ℝ) (i j : ι) : ℝ :=
  |cut o R i j| * w j / w i

def Rows (o : ι) (d : ι → ℝ) (R : ι → ι → ℝ) (w : ι → ℝ) (L : ℝ) : Prop :=
  ∀ i, i ≠ o → (∑ j, cost o R w i j) ≤ d i - L

private theorem young_pair (r x y a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    -(2*x*(r*y)) ≤ |r| *b/a * (x*x) + |r| *a/b * (y*y) := by
  have h : -(2*x*(r*y)) ≤ 2* |r| * |x| * |y| := by
    apply (neg_le_abs _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    exact le_of_eq (by ring)
  apply h.trans
  have s := mul_nonneg (abs_nonneg r) (sq_nonneg (|x| *b-|y| *a))
  rw [sub_sq,mul_pow,mul_pow, sq_abs,sq_abs] at s
  field_simp
  linarith only [s]

omit [Fintype ι] in
private theorem off_pair {R : ι → ι → ℝ} (sym : ∀ i j, R i j = R j i)
    {o : ι} {w x : ι → ℝ} (pw : ∀ i, 0 < w i) (hx : x o = 0) (i j : ι) :
    -(2*x i*(R i j*x j)) ≤
      cost o R w i j * (x i*x i) + cost o R w j i * (x j*x j) := by
  by_cases a : i = o
  · subst i
    simp [hx,cost,cut]
  by_cases b : j = o
  · subst j
    simp [hx,cost,cut]
  simp only [cost,cut,a,b,or_self,ite_false,sym j i]
  exact young_pair _ _ _ _ _ (pw i) (pw j)

private theorem off_bound {R : ι → ι → ℝ} (sym : ∀ i j, R i j = R j i)
    {o : ι} {w x : ι → ℝ} (pw : ∀ i, 0 < w i) (hx : x o = 0) :
    -(∑ i, x i * ∑ j, R i j*x j) ≤
      ∑ i, (∑ j, cost o R w i j) * (x i*x i) := by
  have a := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => off_pair sym pw hx i j))
  simp only [sum_add_distrib, sum_neg_distrib, ← mul_sum, ← sum_mul] at a
  have h : (∑ i, ∑ j, cost o R w j i * (x j*x j)) =
      ∑ i, (∑ j, cost o R w i j) * (x i*x i) := by
    rw [sum_comm]
    simp only [sum_mul]
  rw [h] at a
  simp only [mul_assoc,← mul_sum] at a
  linarith only [a]

/-- Weighted diagonal dominance away from the trial coordinate controls
the quadratic form on the whole coordinate hyperplane. -/
theorem coercive {o : ι} {d w : ι → ℝ} {R : ι → ι → ℝ} {L : ℝ}
    (sym : ∀ i j, R i j = R j i) (pw : ∀ i, 0 < w i) (rows : Rows o d R w L)
    (x : ι → ℝ) (hx : x o = 0) :
    L * dot x x ≤ dot x (act d R x) := by
  have b : ∑ i, (∑ j, cost o R w i j) * (x i*x i) ≤
      ∑ i, (x i*(d i*x i)-L*(x i*x i)) := by
    apply sum_le_sum
    intro i _
    by_cases h : i = o
    · simp [h,hx]
    apply (mul_le_mul_of_nonneg_right (rows i h) (mul_self_nonneg (x i))).trans_eq
    ring
  rw [sum_sub_distrib,← mul_sum] at b
  simp only [dot,act,mul_add,sum_add_distrib]
  linarith only [b, off_bound sym pw hx]

def Eigen (d : ι → ℝ) (R : ι → ι → ℝ) (x : ι → ℝ) (E : ℝ) : Prop :=
  0 < dot x x ∧ ∀ i, act d R x i = E * x i

def combine (a b : ℝ) (x y : ι → ℝ) (i : ι) : ℝ := a*x i+b*y i

omit [DecidableEq ι] in
theorem span_form {d x y : ι → ℝ} {R : ι → ι → ℝ} {E F : ℝ}
    (hx : Eigen d R x E) (hy : Eigen d R y F) (perp : dot x y = 0) (a b : ℝ) :
    dot (combine a b x y) (act d R (combine a b x y)) =
      a^2*E*dot x x + b^2*F*dot y y ∧
    dot (combine a b x y) (combine a b x y) = a^2*dot x x + b^2*dot y y := by
  have e (i : ι) : act d R (combine a b x y) i = a*E*x i+b*F*y i := by
    have t : act d R (combine a b x y) i = a*act d R x i+b*act d R y i := by
      simp only [act,combine,mul_add,sum_add_distrib,mul_sum]
      have hh (k : ℝ) (z : ι → ℝ) :
          ∑ j, R i j * (k * z j) = ∑ j, k * (R i j * z j) := by
        apply sum_congr rfl
        intro _ _
        ring
      rw [hh a x,hh b y]
      ring
    rw [t,hx.2,hy.2]
    ring
  constructor
  · calc
      _ = a^2*E*dot x x + b^2*F*dot y y + a*b*(E+F)*dot x y := by
        simp only [dot,mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        rw [e]
        unfold combine
        ring
      _ = _ := by rw [perp,mul_zero,add_zero]
  · calc
      _ = a^2*dot x x + b^2*dot y y + 2*a*b*dot x y := by
        simp only [dot,mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        unfold combine
        ring
      _ = _ := by rw [perp,mul_zero,add_zero]

/-- At most one of two orthogonal eigenstates can lie below L in energy.
The trial coordinate o need not itself be an eigenstate. -/
theorem second_lower {o : ι} {d w x y : ι → ℝ} {R : ι → ι → ℝ} {L E F : ℝ}
    (sym : ∀ i j, R i j = R j i) (pw : ∀ i, 0 < w i) (rows : Rows o d R w L)
    (hx : Eigen d R x E) (hy : Eigen d R y F) (perp : dot x y = 0) (ord : E ≤ F) :
    L ≤ F := by
  obtain ⟨a,b,hz,hn⟩ : ∃ a b : ℝ, combine a b x y o = 0 ∧
      0 < a^2*dot x x + b^2*dot y y := by
    by_cases h : x o = 0
    · refine ⟨1,0,by simp [combine,h],?_⟩
      simpa using hx.1
    · exact ⟨y o,-x o,by unfold combine; ring,
        add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hx.1.le)
          (mul_pos (sq_pos_of_ne_zero (neg_ne_zero.mpr h)) hy.1)⟩
  have c := coercive sym pw rows _ hz
  obtain ⟨u,v⟩ := span_form hx hy perp a b
  rw [u,v] at c
  apply le_of_mul_le_mul_right _ hn
  linarith only [c,mul_le_mul_of_nonneg_right ord (mul_nonneg (sq_nonneg a) hx.1.le)]

/-- The upper bound on the lower energy and the row inequalities
have distinct roles. No excited-energy bound is assumed. -/
theorem gap_certificate {o : ι} {d w x y : ι → ℝ} {R : ι → ι → ℝ} {L E F U δ : ℝ}
    (sym : ∀ i j, R i j = R j i) (pw : ∀ i, 0 < w i) (rows : Rows o d R w L)
    (hx : Eigen d R x E) (hy : Eigen d R y F) (perp : dot x y = 0) (ord : E ≤ F)
    (groundUpper : E ≤ U) (sep : δ ≤ L-U) :
    δ ≤ gap E F :=
  quantified_gap_of_bounds _ _ _ _ _ groundUpper
    (second_lower sym pw rows hx hy perp ord) sep

/-- A finite certificate whose matrix size, weights, and trial coordinate
can all vary with the cutoff. All energy data are in the same units. -/
def Certified (E F δ : ℝ) : Prop :=
  ∃ (n : ℕ) (o : Fin n) (d w x y : Fin n → ℝ) (R : Fin n → Fin n → ℝ) (L U : ℝ),
    (∀ i j, R i j = R j i) ∧ (∀ i, 0 < w i) ∧ Rows o d R w L ∧
    Eigen d R x E ∧ Eigen d R y F ∧ dot x y = 0 ∧ E ≤ F ∧ E ≤ U ∧ δ ≤ L-U

theorem certified_bound {E F δ : ℝ} (c : Certified E F δ) : δ ≤ gap E F := by
  obtain ⟨_,_,_,_,_,_,_,_,_,s,p,r,h,k,t,o,e,l⟩ := c
  exact gap_certificate s p r h k t o e l

theorem uniform_of_rows (E F : ℕ → ℕ → ℝ) {δ : ℝ} (h : 0 < δ)
    (cert : ∀ n v, Certified (E n v) (F n v) δ) : UniformGap E F :=
  ⟨δ,h,fun n v => certified_bound (cert n v)⟩


namespace Four

/- The real Hamiltonian has blocks [[0,2],[2,3]] and [[2,2],[2,5]].
Coordinate 0 is the trial direction. The bare row bound on the other
coordinates is zero. Positive weights raise it to exactly one. -/
def vec (a b c d : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

def diag := vec 0 3 2 5

def interaction (i j : Fin 4) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
    then 2 else 0

def weights := vec 1 1 2 1
def vacuum := vec 2 (-1) 0 0
def excited := vec 0 0 2 (-1)
def trial := vec 1 0 0 0

theorem symmetry : ∀ i j, interaction i j = interaction j i := by
  intro i j
  unfold interaction
  congr 1
  apply propext; tauto

theorem positive : ∀ i, 0 < weights i := by
  intro i
  fin_cases i <;> norm_num +decide [weights,vec]

theorem weighted : Rows 0 diag interaction weights 1 := by
  intro i h
  fin_cases i <;> norm_num +decide [cost,cut,Fin.sum_univ_four,weights,diag,vec,interaction] at *

theorem unweighted {L : ℝ} (h : Rows 0 diag interaction (fun _ => 1) L) : L ≤ 0 := by
  have t := h 2 (by decide)
  norm_num +decide [cost,cut,Fin.sum_univ_four,diag,vec,interaction] at t
  linarith

theorem vacuum_eigen : Eigen diag interaction vacuum (-1) := by
  constructor
  · norm_num +decide [dot,Fin.sum_univ_four,vacuum,vec]
  intro i
  fin_cases i <;> norm_num +decide [act,Fin.sum_univ_four,vacuum,vec,interaction,diag]

theorem excited_eigen : Eigen diag interaction excited 1 := by
  constructor
  · norm_num +decide [dot,Fin.sum_univ_four,excited,vec]
  intro i
  fin_cases i <;> norm_num +decide [act,Fin.sum_univ_four,excited,vec,interaction,diag]

theorem orthogonal : dot vacuum excited = 0 := by
  norm_num +decide [dot,Fin.sum_univ_four,excited,vacuum,vec]

theorem trial_energy : dot trial trial = 1 ∧ dot trial (act diag interaction trial) = 0 := by
  norm_num +decide [dot,act,Fin.sum_univ_four,interaction,diag,trial,vec]

theorem trial_certificate : Certified (-1) 1 1 :=
  ⟨4,0,diag,weights,vacuum,excited,interaction,1,dot trial (act diag interaction trial),
    symmetry,positive,weighted,vacuum_eigen,excited_eigen,orthogonal,
    by norm_num, by rw [trial_energy.2]; norm_num, by rw [trial_energy.2]; norm_num⟩

/-- A direct check of the lower end of the spectrum by completing squares. -/
theorem ground_form (z : Fin 4 → ℝ) :
    dot z (act diag interaction z) + dot z z =
      (z 0 + 2*z 1)^2 + (z 2 + 2*z 3)^2 + 2*(z 2)^2 + 2*(z 3)^2 := by
  norm_num +decide [dot,act,Fin.sum_univ_four,interaction,diag,vec]
  ring

theorem ground_min (z : Fin 4 → ℝ) : (-1)*dot z z ≤ dot z (act diag interaction z) := by
  linarith only [ground_form z,sq_nonneg (z 0+2*z 1),sq_nonneg (z 2+2*z 3),
    sq_nonneg (z 2),sq_nonneg (z 3)]

/-- This bound is attained by the vector excited. -/
theorem first_min (z : Fin 4 → ℝ) (h : dot vacuum z = 0) :
    dot z z ≤ dot z (act diag interaction z) := by
  norm_num +decide [dot,Fin.sum_univ_four,vacuum,vec] at h
  have hv : z 1 = 2*z 0 := by linarith
  have e : dot z (act diag interaction z) - dot z z =
      15*(z 0)^2 + (z 2+2*z 3)^2 := by
    norm_num +decide [dot,act,Fin.sum_univ_four,interaction,diag,vec,hv]
    ring
  linarith only [e,sq_nonneg (z 0),sq_nonneg (z 2+2*z 3)]

/-- Two attained variational minima certify the exact gap of this model. -/
theorem sharp :
    Eigen diag interaction vacuum (-1) ∧ Eigen diag interaction excited 1 ∧
    dot vacuum excited = 0 ∧
    (∀ z, (-1)*dot z z ≤ dot z (act diag interaction z)) ∧
    (∀ z, dot vacuum z = 0 → dot z z ≤ dot z (act diag interaction z)) ∧
    gap (-1) 1 = 2 :=
  ⟨vacuum_eigen,excited_eigen,orthogonal,ground_min,first_min,by norm_num [gap]⟩


end Four

namespace Obstruction
open Four

/- Keep the trial coordinate fixed. The three other coordinates have
diagonal 2 and pairwise coupling +1. The form is the sum of the squared
norm and the square of the coordinate sum on that subspace. -/
def mass := vec 0 2 2 2
def links (i j : Fin 4) : ℝ := if i = 0 ∨ j = 0 ∨ i = j then 0 else 1
def mode := vec 0 1 (-1) 0

theorem symmetric (i j : Fin 4) : links i j = links j i := by
  fin_cases i <;> fin_cases j <;> norm_num +decide [links]

theorem form (x : Fin 4 → ℝ) :
    dot x (act mass links x) =
      (x 1)^2 + (x 2)^2 + (x 3)^2 + (x 1+x 2+x 3)^2 := by
  norm_num +decide [dot,act,Fin.sum_univ_four,links,mass,vec]
  ring

theorem low : Eigen mass links trial 0 := by
  constructor
  · norm_num +decide [dot,Fin.sum_univ_four,trial,vec]
  intro i
  fin_cases i <;> norm_num +decide [act,Fin.sum_univ_four,trial,vec,links,mass]

theorem high : Eigen mass links mode 1 := by
  constructor
  · norm_num +decide [dot,Fin.sum_univ_four,mode,vec]
  intro i
  fin_cases i <;> norm_num +decide [act,Fin.sum_univ_four,mode,vec,links,mass]

theorem exact_one :
    Eigen mass links trial 0 ∧ Eigen mass links mode 1 ∧ dot trial mode = 0 ∧
    (∀ x, 0 ≤ dot x (act mass links x)) ∧
    (∀ x, dot trial x = 0 → dot x x ≤ dot x (act mass links x)) := by
  refine ⟨low,high,?_,?_,?_⟩
  · norm_num +decide [dot,Fin.sum_univ_four,trial,mode,vec]
  · intro x
    rw [form]
    positivity
  intro x hx
  rw [form]
  norm_num +decide [dot,Fin.sum_univ_four,trial,vec] at hx ⊢
  rw [hx]
  linarith only [sq_nonneg (x 1+x 2+x 3)]

/-- No positive choice of weights can prove a positive lower bound by
the Rows test at this coordinate, even though the actual gap is one. -/
theorem weights_fail {L : ℝ} {w : Fin 4 → ℝ} (p : ∀ i, 0 < w i)
    (h : Rows 0 mass links w L) : L ≤ 0 := by
  have i := h 1 (by decide)
  have j := h 2 (by decide)
  have k := h 3 (by decide)
  norm_num +decide [cost,cut,Fin.sum_univ_four,mass,vec,links] at i j k
  rw [← add_div, div_le_iff₀ (p 1)] at i
  rw [← add_div, div_le_iff₀ (p 2)] at j
  rw [← add_div, div_le_iff₀ (p 3)] at k
  apply le_of_mul_le_mul_right _ (add_pos (add_pos (p 1) (p 2)) (p 3))
  linarith only [i,j,k]


end Obstruction
end YangMillsAudit.Spectral
end

/-!
# A conditional bridge via decay, with physical units explicit

Only scalar spectral sums and their pointwise limits are modeled here.
The probes must see each excitation down to arbitrarily small energy
neighbourhoods. Neither that property nor construction of a continuum
gauge theory follows from finite-dimensional matrix bounds alone.
-/
noncomputable section
namespace YangMillsAudit.EarlierTransfer
open Finset Filter Topology Real Spectral

/-- Finite nonnegative spectrum of a vacuum-subtracted correlator.
The energies are in lattice units. The step has physical time units. -/
structure Sample where
  modes : ℕ
  step : ℝ
  positive : 0 < step
  weight : Fin modes → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  energy : Fin modes → ℝ

def value (s : Sample) (t : ℕ) : ℝ :=
  ∑ i, s.weight i * exp (-(s.energy i / s.step * t))

def budget (s : Sample) := ∑ i, s.weight i

theorem decay {s : Sample} {δ B : ℝ} (bound : budget s ≤ B)
    (lower : ∀ i, s.step * δ ≤ s.energy i) (t : ℕ) :
    value s t ≤ B * exp (-(δ*t)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right bound (exp_pos _).le)
  unfold value budget
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (s.nonneg i)
  apply exp_le_exp.mpr
  exact neg_le_neg (mul_le_mul_of_nonneg_right
    (physical_gap_from_dimensionless _ _ _ s.positive (lower i)) (Nat.cast_nonneg t))

/-- A coordinate certificate can be used in place of a postulated
lower bound for each of the excited energies represented by a probe. -/
def realizes (s : Sample) (δ : ℝ) : Prop :=
  ∃ E : ℝ, ∀ i, Certified E (E+s.energy i) (s.step*δ)

theorem from_rows {s : Sample} {δ : ℝ} (h : realizes s δ) :
    ∀ i, s.step * δ ≤ s.energy i := by
  obtain ⟨E,c⟩ := h
  intro i
  simpa [gap] using certified_bound (c i)

variable {ι : Type*}

/-- For each candidate excitation, some probe has positive spectral mass
no higher than E + ε, in the form of a lower bound for its correlator. -/
def visible (C : ι → ℕ → ℝ) (E : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p : ι, ∃ c : ℝ, 0 < c ∧
    ∀ t : ℕ, c * exp (-((E+ε)*t)) ≤ C p t

theorem separate_rates {c B d e : ℝ} (positive : 0 < c)
    (h : ∀ t : ℕ, c * exp (-(e*t)) ≤ B * exp (-(d*t))) : d ≤ e := by
  by_contra! lt
  obtain ⟨t,r⟩ := exists_nat_gt (B / (c*(d-e)))
  have u := (div_lt_iff₀ (mul_pos positive (sub_pos.mpr lt))).mp r
  have p := mul_le_mul_of_nonneg_right (h t) (exp_pos (d*t)).le
  rw [mul_assoc,←exp_add,mul_assoc B,←exp_add,neg_add_cancel,exp_zero,mul_one] at p
  have q := (mul_le_mul_of_nonneg_left (add_one_le_exp (-(e*t)+d*t)) positive.le).trans p
  linarith only [u,q,positive]

theorem visible_gap {C : ι → ℕ → ℝ} {δ E : ℝ}
    (upper : ∀ p, ∃ B, ∀ t : ℕ, C p t ≤ B * exp (-(δ*t))) (h : visible C E) :
    δ ≤ E := by
  by_contra! e
  obtain ⟨p,c,hc,l⟩ := h ((δ-E)/2) (by linarith)
  obtain ⟨B,b⟩ := upper p
  have := separate_rates hc (fun t => (l t).trans (b t))
  linarith

/-- The upper bound follows from pointwise convergence, not from a
hypothesis directly asserting spectral inclusion. This works along any
sequence of finite cutoffs satisfying the displayed assumptions. -/
theorem continuum {C : ι → ℕ → ℝ} {δ : ℝ} {s : ι → ℕ → Sample}
    (hδ : 0 < δ)
    (bounds : ∀ p, ∃ B, ∀ᶠ n in atTop, budget (s p n) ≤ B)
    (energies : ∀ p, ∀ᶠ n in atTop, ∀ i, (s p n).step * δ ≤ (s p n).energy i)
    (conv : ∀ p t, Tendsto (fun n => value (s p n) t) atTop (𝓝 (C p t)))
    (excitation : ℝ → Prop) (detect : ∀ E, excitation E → visible C E) :
    ContinuumGap excitation := by
  refine ⟨δ,hδ,fun E h => visible_gap ?_ (detect E h)⟩
  intro p
  obtain ⟨B,b⟩ := bounds p
  refine ⟨B,fun t => le_of_tendsto (conv p t) ?_⟩
  filter_upwards [b,energies p] with n hb hl
  exact decay hb hl t

theorem continuum_of_rows {C : ι → ℕ → ℝ} {δ : ℝ} {s : ι → ℕ → Sample}
    (hδ : 0 < δ)
    (bounds : ∀ p, ∃ B, ∀ᶠ n in atTop, budget (s p n) ≤ B)
    (cert : ∀ p, ∀ᶠ n in atTop, realizes (s p n) δ)
    (conv : ∀ p t, Tendsto (fun n => value (s p n) t) atTop (𝓝 (C p t)))
    (excitation : ℝ → Prop) (detect : ∀ E, excitation E → visible C E) :
    ContinuumGap excitation :=
  continuum hδ bounds (fun p => (cert p).mono fun _ h => from_rows h) conv excitation detect

/-- A fixed dimensionless lower bound combined with step → 0
kills every finite positive-time correlator of bounded spectral mass. -/
theorem collapse {s : ℕ → Sample} {B c : ℝ} (hc : 0 < c)
    (lim : Tendsto (fun n => (s n).step) atTop (𝓝 0))
    (bound : ∀ n, budget (s n) ≤ B)
    (energies : ∀ n i, c ≤ (s n).energy i) {t : ℕ} (ht : 0 < t) :
    Tendsto (fun n => value (s n) t) atTop (𝓝 0) := by
  have grow : Tendsto (fun n => c / (s n).step * t) atTop atTop :=
    cutoff_diverges (a:=fun n => (s n).step) hc (fun n => (s n).positive) lim
      (fun n => le_mul_of_one_le_right (div_pos hc (s n).positive).le
        (by exact_mod_cast ht))
  have z := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp grow)).const_mul B
  rw [mul_zero] at z
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
  · exact Eventually.of_forall fun n => sum_nonneg fun i _ =>
      mul_nonneg ((s n).nonneg i) (exp_pos _).le
  · refine Eventually.of_forall fun n => decay (bound n) ?_ t
    intro i
    rw [mul_div_cancel₀ _ (s n).positive.ne']
    exact energies n i

end YangMillsAudit.EarlierTransfer
end

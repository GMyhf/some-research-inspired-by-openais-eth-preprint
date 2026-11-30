import Paper7.CircuitLanguageFields
import Paper7.ReductionVerifierModel
import Mathlib.Data.Fintype.BigOperators

/-! Variable-length lossless codes and genuinely shorter witness seeds
have different counting requirements. The witness tests below call the
original fixed verifier on its actual paired word. -/

namespace Paper7.CircuitLanguages.Witness
open ReductionLanguages WordSimulation.MultiTape
open scoped BigOperators
abbrev Bits (n : ℕ) := Fin n→Bool
abbrev Short (D : ℕ) := (i : Fin (D+1)) × Bits i.val

theorem short_card (D : ℕ) : Fintype.card (Short D)=2^(D+1)-1 := by
  have sum (k : ℕ) : (∑i:Fin k,2^i.val)=2^k-1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.coe_castSucc,Fin.val_last,ih,pow_succ]
      have := Nat.two_pow_pos k
      omega
  simpa [Short,Bits,Fintype.card_sigma] using sum (D+1)

theorem lossless_width (n D : ℕ) (encode : Bits n→List Bool) (decode : List Bool→Option (Bits n))
    (restores : ∀x,decode (encode x)=some x) (bounded : ∀x,(encode x).length≤D) : n≤D := by
  let f (x : Bits n) : Short D := ⟨⟨(encode x).length,Nat.lt_succ_of_le (bounded x)⟩,(encode x).get⟩
  have inject : Function.Injective f := by
    intro x y h
    have c := congrArg (fun s : Short D => List.ofFn s.2) h
    simp only [f,List.ofFn_get] at c
    exact Option.some.inj ((restores x).symm.trans ((congrArg decode c).trans (restores y)))
  have c := Fintype.card_le_of_injective f inject
  rw [short_card] at c
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at c
  by_contra! less
  have bound := Nat.pow_le_pow_right (by decide : 0<2) less
  have pos := Nat.two_pow_pos (D+1)
  omega

def verify (V : Verifier) (x : Input) (y : Bits m) :=
  (run V.decider.machine (V.decider.initial (pair x y)) (V.time x m)).register V.decider.accept

def seeds (V : Verifier) (x : Input) (expand : Bits d→Bits m) :=
  Finset.univ.filter (fun u => verify V x (expand u)=true)

theorem seed_yes (V : Verifier) (x : Input) (expand : Bits d→Bits m)
    (cover : (∃y:Bits m,Accepts V.decider (pair x y))→∃u,Accepts V.decider (pair x (expand u))) :
    (seeds V x expand).Nonempty ↔ ∃y:Bits m,Accepts V.decider (pair x y) := by
  constructor
  · rintro ⟨u,mem⟩
    exact ⟨expand u,(V.accepts x _).mpr (Finset.mem_filter.mp mem).2⟩
  · intro yes
    obtain ⟨u,hit⟩ := cover yes
    exact ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(V.accepts x _).mp hit⟩⟩

theorem seed_counts (V : Verifier) (x : Input) (expand : Bits d→Bits m) :
    (seeds V x expand).card=∑y:Bits m,((seeds V x expand).filter (fun u => expand u=y)).card := by
  classical
  simpa using (Finset.sum_card_fiberwise_eq_card_filter (seeds V x expand) Finset.univ expand).symm

theorem no_parsimonious_shrink (n C : ℕ) (large : C<n) (target : Finset (Bits (C*n))) :
    target.card<2^(n^2) := by
  have cap : target.card≤2^(C*n) := by simpa [Bits] using Finset.card_le_univ target
  exact cap.trans_lt (Nat.pow_lt_pow_right (by decide) (by
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_right large (by omega)))

def uniqueWord (n extra : ℕ) (x : Bits n) : Bits (n+extra) := Fin.append x (fun _ => false)

theorem independent_seeds (n extra d : ℕ) (expand : Bits d→Bits (n+extra))
    (covered : ∀x : Bits n,∃u,expand u=uniqueWord n extra x) : n≤d := by
  classical
  choose chooseSeed hseed using covered
  have one : Function.Injective chooseSeed := by
    intro x y h
    have eq := (hseed x).symm.trans ((congrArg expand h).trans (hseed y))
    funext i
    simpa [uniqueWord] using congrFun eq (Fin.castAdd extra i)
  have size := Fintype.card_le_of_injective chooseSeed one
  simp [Bits] at size
  by_contra! gt
  exact (Nat.not_lt_of_ge size) (Nat.pow_lt_pow_right (by decide : 1<2) gt)

theorem aware_empty (n extra : ℕ) (x : Bits n) :
    ∃out : Bits n→Bits 0→Bits (n+extra),∀s,out x s=uniqueWord n extra x :=
  ⟨fun z _ => uniqueWord n extra z,fun _ => rfl⟩

end Paper7.CircuitLanguages.Witness
#print axioms Paper7.CircuitLanguages.Witness.lossless_width
#print axioms Paper7.CircuitLanguages.Witness.independent_seeds

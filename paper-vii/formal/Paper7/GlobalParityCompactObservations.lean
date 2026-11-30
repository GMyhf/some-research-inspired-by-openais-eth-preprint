import Paper7.GlobalParityMomentCircuit
import Paper7.GlobalParitySmallSupport

/-! The positive child at exponent zero gives total parity. At exponent
one, only the n actual input coordinates are needed, independently of
the ambient power-of-two extension width. -/
noncomputable section
namespace Paper7.GlobalParityMoment
open GlobalParityBinaryTower GlobalParityBinaryQuadratic GlobalParityTowerPower GlobalParityTowerWords GlobalParityRawSamples
open PermissionFixedPhysicalMap QuadraticVerifier.RankReduction.Tape NativeBinary
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical BigOperators
def firstCoordinate (i:ℕ):Fin (width i):=⟨0,by rw [dimension];exact Nat.two_pow_pos _⟩
theorem unit_first (i:ℕ):(tower i).coords 1 (firstCoordinate i)=1:=by
  rw [←unit_];induction i with
  | zero=>rfl
  | succ i ih=>
    change Fin.append (unit i) 0 (Fin.castAdd (width i) (firstCoordinate i))=1
    rw [Fin.append_left];exact ih
theorem original_digit (i:ℕ) (w:Fin n→Bool) (hi:n≤width i) (a:Fin n):
    (tower i).coords (element i (List.ofFn w)) (Fin.castLE hi a)=bitEquiv.symm (w a):=by
  rw [element,LinearEquiv.apply_symm_apply]
  change bitEquiv.symm (memory (List.ofFn w) (a.val:ℕ))=_
  rw [memory_at _ ⟨a.val,by simp⟩];simp
structure Compact where
  x:Input
  n:ℕ
  pos:0<n
def compactProbe (q:Compact):Fin (q.n+1)→Probe:=Fin.cases
  ⟨q.x,q.n,q.pos,0,firstCoordinate (level q.n)⟩
  (fun j=>⟨q.x,q.n,q.pos,1,Fin.castLE (widths q.n q.pos).1 j⟩)
def reading (V:Verifier) (q:Compact) (k:Fin (q.n+1)):F:=
  let r:=compactProbe q k;sample V r.x r.n r.j r.a
def pin (V:Verifier) (q:Compact) (w:yes V q.x q.n):Fin q.n→F:=fun j=>bitEquiv.symm (w.val j)
theorem distinct_pin (V:Verifier) (q:Compact):Function.Injective (pin V q):=by
  intro x y h;apply Subtype.ext;funext j;exact bitEquiv.symm.injective (congrFun h j)
theorem compact_values (V:Verifier) (q:Compact):
    reading V q=GlobalParitySmallSupport.observation (pin V q) Finset.univ:=by
  funext r;induction r using Fin.cases with
  | zero=>
    simp only [reading,compactProbe,GlobalParitySmallSupport.observation,Fin.cases_zero]
    change sample V q.x q.n 0 (firstCoordinate (level q.n))=GlobalParitySmallSupport.total.eval (Finset.univ:Finset (yes V q.x q.n))
    rw [GlobalParitySmallSupport.total_value,Finset.card_univ,sample,GlobalParityHankel.moment,map_sum,Finset.sum_apply]
    simp only [pow_zero,unit_first,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  | succ r=>
    simp only [reading,compactProbe,GlobalParitySmallSupport.observation,Fin.cases_succ]
    change sample V q.x q.n 1 (Fin.castLE (widths q.n q.pos).1 r)=(GlobalParitySmallSupport.column (pin V q) r).eval Finset.univ
    rw [GlobalParitySmallSupport.columns,sample,GlobalParityHankel.moment,map_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl;intro w _
    rw [pow_one];exact original_digit _ w.val _ r
def card_ (V:Verifier) (q:Compact):=Fintype.card (yes V q.x q.n)
theorem exact_one (V:Verifier) (q:Compact) (cap:card_ V q≤1):
    (reading V q 0=1) ↔ card_ V q=1:=by
  have eq:=congrFun (compact_values V q) 0
  change reading V q 0=GlobalParitySmallSupport.total.eval Finset.univ at eq
  rw [GlobalParitySmallSupport.total_value,Finset.card_univ] at eq
  change reading V q 0=((card_ V q:ℕ):F) at eq
  rw [eq];interval_cases h:card_ V q <;>decide
theorem exact_small (V:Verifier) (q:Compact):
    (card_ V q≤2→GlobalParitySmallSupport.decode (reading V q)=card_ V q) ∧
    (card_ V q≤3→(GlobalParitySmallSupport.decode (reading V q)≠0↔0<card_ V q)):=by
  rw [compact_values]
  constructor
  · intro h
    simpa only [Finset.card_univ] using GlobalParitySmallSupport.exact_two (pin V q) (distinct_pin V q) Finset.univ (by simpa only [Finset.card_univ] using h)
  · intro h
    rw [GlobalParitySmallSupport.decision_three (pin V q) (distinct_pin V q) Finset.univ (by simpa only [Finset.card_univ] using h),←Finset.card_pos,Finset.card_univ]
    rfl
#print axioms exact_one
#print axioms exact_small
end Paper7.GlobalParityMoment
end

import Paper7.DegreeThreeExactCompact
import Paper7.NativeValueCNFRootReduction

/-! A genuine polynomial-time verifier and its original witness predicate
are carried through the named circuit, physical gate clauses, phase copies
and exact-one rows. All equivalences use restriction or unique extension. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.ExactVerifier
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation CountCompiler
  ReductionLanguages CircuitEncoding NativeValueOracle DefinitionalCNF
open scoped Classical
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 1800000
open NativeDfsLeaf
structure Target where
  n:ℕ
  m:ℕ
  T:ExactTable n m
def Target.raw (o:Target):=o.T.raw

def gateEquiv {w:ℕ} (c:Circuit (Fin w)) (pos:0<w):
    {x//Holds (GlobalParityNamedRequest.ready c pos).f x}≃{x:Fin w→Bool//c.eval x=true}:=by
  let d:=PermissionFixedBinaryRows.circuit (PermissionFixedGateNumbers.zeroInput pos) c
  let f:=PermissionFixedNamedCNF.core c pos [] (by simp)
  have empty_:PermissionFixedNamedCNF.public_ (w:=w) c.gates [] (by simp)=[]:=rfl
  have eq:f=rename finSumFinEquiv (CircuitEncoding.formula d):=by
    unfold f PermissionFixedNamedCNF.core;rw [empty_,List.append_nil];rfl
  have back:{x//Holds f x}≃{y//Holds (CircuitEncoding.formula d) y}:=by
    rw [eq];exact Equiv.subtypeEquiv (finSumFinEquiv.symm.arrowCongr (Equiv.refl Bool)) (fun _=>holds_rename ..)
  exact (((PermissionFixedPhaseCloning.numeric f).trans back).trans (CircuitEncoding.solutionEquiv d)).trans
    (Equiv.subtypeEquivRight (fun x=>(congrArg (·=true) (PermissionFixedBinaryRows.value _ c x)).to_iff))

variable (V:Verifier) (c d:ℕ)
private theorem positive_ (pc:0<c) (x:Input):0<(CountCompiler.circuit V c d x).inputs:=by
  rw [(CountCompiler.exact V c d x).1];exact Nat.mul_pos pc (pow_pos (Nat.succ_pos _) _)

def input (pc:0<c) (x:Input):ExactCompact.Inp:=
  ⟨CNFRoot.job V c d pc x,GlobalParityNamedRequest.bound (FixedDensity.named V c d x) (positive_ V c d pc x)⟩
def positive (pc:0<c) (x:Input):Target:=⟨_,_,ExactCompact.out (input V c d pc x)⟩

theorem positive_file (pc:0<c):Prints Fields.bits (fun x=>(positive V c d pc x).raw):=
  (CNFRoot.formed V c d pc).then_ ((Capped.totalize ExactCompact.original).reindex (input V c d pc))

abbrev Witness (V:Verifier) (c d:ℕ) (x:Input):=
  {y:Fin (witnessCount c d x.1)→Bool//Accepts V.decider (ReductionLanguages.pair x y)}
def positive_models (pc:0<c) (x:Input):Witness V c d x≃(positive V c d pc x).T.Models:=
  ((Equiv.subtypeEquivRight (fun y=>(ExactWidth.truth V x (witnessCount c d x.1) y).symm)).trans
    (gateEquiv (FixedDensity.named V c d x) (positive_ V c d pc x)).symm).trans (ExactCompact.models (input V c d pc x))

def zeroFormula (b:Bool):CNF (Fin 0):=if b then [] else [[]]
def tiny (b:Bool):Target:=⟨_,_,ExactGate.table (ExactGate.source (zeroFormula b))⟩
def zero (x:Input):Target:=tiny (CNFRoot.zeroAnswer V x)
theorem zero_file:Prints Fields.bits (fun x=>(zero V x).raw):=by
  have flag:Prints Fields.bits (fun x=>[CNFRoot.zeroAnswer V x]):=
    CNFRoot.empty_file.then_ ((GlobalParityClockedVerifier.simulated V.decider V.coefficient V.degree).reindex CNFRoot.emptyRequest)
  apply (MaskFile.choose flag (constant Fields.bits (tiny true).raw) (constant Fields.bits (tiny false).raw)).congr
  intro x;unfold zero;cases CNFRoot.zeroAnswer V x <;>rfl

def zero_models (x:Input):Witness V 0 d x≃(zero V x).T.Models:=by
  let b:=CNFRoot.zeroAnswer V x
  have same (y:Fin 0→Bool):Accepts V.decider (ReductionLanguages.pair x y)↔Holds (zeroFormula b) y:=by
    have z:y=(fun _:Fin 0=>false):=Subsingleton.elim ..
    rw [z];change Accepts V.decider (CNFRoot.emptyRequest x)↔_
    rw [←CNFRoot.original_clock V]
    change b=true ↔_
    cases b <;>simp [Holds,zeroFormula,clauseValue]
  have eq:witnessCount 0 d x.1=0:=Nat.zero_mul _
  unfold Witness
  rw [eq]
  exact (Equiv.subtypeEquivRight same).trans (ExactGate.original (zeroFormula b) (by cases b <;>simp [zeroFormula]))

def target (x:Input):Target:=if pc:0<c then positive V c d pc x else zero V x
theorem original:Prints Fields.bits (fun x=>(target V c d x).raw):=by
  by_cases pc:0<c
  · simpa [target,pc] using positive_file V c d pc
  · simpa [target,pc] using zero_file V

def models (x:Input):Witness V c d x≃(target V c d x).T.Models:=by
  by_cases pc:0<c
  · unfold target;rw [dif_pos pc];exact positive_models V c d pc x
  · have h:c=0:=by omega
    unfold target;rw [dif_neg pc];subst c;exact zero_models V d x

theorem live (x:Input):(target V c d x).T.Live:=by
  by_cases pc:0<c
  · rw [target,dif_pos pc];exact ExactCompact.live (input V c d pc x)
  · rw [target,dif_neg pc];exact ExactGate.live (ExactGate.source (zeroFormula (CNFRoot.zeroAnswer V x)))

theorem counted (x:Input):Nat.card (target V c d x).T.Models=ReductionLanguages.paths V c d x:=
  Nat.card_congr (models V c d x).symm

theorem hardness {f:Input→ℕ} (hf:SharpP f):∃a:Input→Target,Prints Fields.bits (fun x=>(a x).raw) ∧
    ∀x,(a x).T.Live ∧ Nat.card (a x).T.Models=f x:=by
  obtain ⟨D,k,e,ok⟩:=hf
  exact ⟨target D k e,original D k e,fun x=>⟨live D k e x,(counted D k e x).trans (ok x).symm⟩⟩
end Paper7.DegreeThreeHamiltonian.ExactVerifier
#print axioms Paper7.DegreeThreeHamiltonian.ExactVerifier.original
#print axioms Paper7.DegreeThreeHamiltonian.ExactVerifier.models
#print axioms Paper7.DegreeThreeHamiltonian.ExactVerifier.hardness

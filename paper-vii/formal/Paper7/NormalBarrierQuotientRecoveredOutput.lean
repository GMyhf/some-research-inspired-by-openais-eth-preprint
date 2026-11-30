import Paper7.NormalBarrierQuotientGaussianRun
import Paper7.NormalBarrierQuotientTriangularFile
import Paper7.NormalBarrierQuotientShiftSearch
import Paper7.NormalBarrierQuotientPhysicalOutput

/-! The matrix columns come from actual translated circuit queries. The
quotient truth table evaluates the source on the representatives produced
by binary back substitution. On a full slice this output is minimal. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Recovered
open QuadraticVerifier BinaryBasis RankReduction.Tape TraceSlices LinearMap
open BinaryModulus.Physical BinaryModulus.Physical.Voting Gaussian

def ls (p : Case) : List (Item (k_ p)) := basis_ (fn_ p)
def d (p : Case) := (ls p).length
def M (p : Case) : X (k_ p)→ₗ[F]X (d p) := matrix (ls p)
def C (p : Case) := FieldOrder.predicate p.ar.p
def T (p : Case) : X (k_ p)→ₗ[F]X p.ar.p.w := ChooseSlice.linear p.ar p.b
def task (p : Case) (i : Fin p.ar.p.w) : ShiftSearch.Task := ⟨p.ar,p.b,unit i⟩
def rep (p : Case) (i : Fin p.ar.p.w) := Coordinates.reverse_ (k_ p) (ShiftSearch.witness (task p i))
def col (p : Case) (i : Fin p.ar.p.w) := matrix (ls p) (rep p i)
def lift_ (p : Case) := (Pi.basisFun F (Fin p.ar.p.w)).constr F (rep p)
def value (p : Case) (y : X (d p)) := fn_ p (Triangular.inverse (ls p) y)
def data (p : Case) : Output p.ar.p.w :=
  ⟨d p,Vector.ofFn (fun i=>packed (col p i)),Vector.ofFn (fun j=>value p (numbered (d p) j))⟩

theorem numbered_big (n : ℕ) (j : Fin (2^n)) : numbered n j=Coordinates.big n j.val := by
  induction n with
  | zero=>exact Subsingleton.elim ..
  | succ n ih=>
    let b:=finCongr (pow_succ' 2 n) j
    let p : Fin 2×Fin (2^n):=finProdFinEquiv.symm b
    have back:=congrArg Fin.val ((finProdFinEquiv (m:=2) (n:=2^n)).apply_symm_apply b)
    change p.2.val+2^n*p.1.val=j.val at back
    change (Fin.cons (p.1:F) (numbered n p.2) : X (n+1))=_
    rw [ih,←back,Nat.add_comm p.2.val (2^n*p.1.val),Coordinates.block n p.2.val p.2.isLt p.1]

theorem chart (p : Case) (v : X (k_ p)) : T p (Coordinates.reverse_ (k_ p) v)=TranslatedPoint.T p.ar p.b v := by
  have back : Coordinates.reverse_ (k_ p) (Coordinates.reverse_ (k_ p) v)=v := funext (fun i=>congrArg v (Fin.rev_rev i))
  exact congrArg (fun u : X (k_ p)=>TraceSlices.probe (FieldOrder.K p.ar.p) (FieldOrder.element p.ar.p p.b) (BinaryModulus.chart p.ar.p.m u)) back

theorem consequence (p : Case) (onto : Function.Surjective (signature (C p) (T p))) :
    (signature (C p) (T p)).comp (lift_ p)=quotient (C p) := by
  apply (Pi.basisFun F (Fin p.ar.p.w)).ext;intro i
  have full := TranslatedPoint.onto p.ar p.b onto
  have hit:=(ShiftSearch.correct (task p i) full).2.2
  rw [LinearMap.comp_apply,lift_,Module.Basis.constr_basis]
  change quotient (C p) (T p (Coordinates.reverse_ _ (ShiftSearch.witness (task p i))))=_
  rw [chart,←unit_eq];exact hit

theorem matrix_link (p : Case) : outputMap (data p)=(M p).comp (lift_ p) := by
  apply (Pi.basisFun F (Fin p.ar.p.w)).ext;intro i
  have lift_eq : lift_ p (Pi.basisFun F (Fin p.ar.p.w) i)=rep p i := Module.Basis.constr_basis ..
  funext j
  change form (packed _) (Pi.basisFun F (Fin p.ar.p.w) i)=M p (lift_ p (Pi.basisFun F (Fin p.ar.p.w) i)) j
  rw [lift_eq,unit_value,entry_packed]
  change BinaryBasis.entry ((data p).columns[i.val]) j=_
  simp only [data,Vector.getElem_ofFn,entry_packed];rfl

theorem table (p : Case) (x : X p.ar.p.w) : outputBit (data p) x=value p (outputMap (data p) x) := by
  change (Vector.ofFn (fun j=>value p (numbered (d p) j)))[((numbered (d p)).symm (outputMap (data p) x)).val]=_
  simp only [Vector.getElem_ofFn];exact congrArg (value p) ((numbered (d p)).apply_symm_apply _)

set_option maxHeartbeats 750000 in
theorem exact (p : Case) (onto : Function.Surjective (signature (C p) (T p))) :
    (data p).rank=dimension (C p) ∧ Function.Surjective (outputMap (data p)) ∧
    (∀ x,outputBit (data p) x=C p x) ∧
    ∀ e (L : X p.ar.p.w→ₗ[F]X e) (g : X e→Bool), C p=g ∘ L → (data p).rank≤e := by
  have full : (data p).rank=dimension (C p) := (dimension_ (fn_ p)).trans ((score_full ..).mpr onto)
  have eq_ : LinearMap.ker (M p)=LinearMap.ker (signature (C p) (T p)) :=
    (kernel (fn_ p)).trans (full_kernel (C p) (T p) onto)
  have sig (x:X p.ar.p.w) : signature (C p) (T p) (lift_ p x)=quotient (C p) x := DFunLike.congr_fun (consequence p onto) x
  refine ⟨full,?_,?_,fun e L g eq=>full ▸ smallest (C p) L g eq⟩
  · intro y;have ontoM : Function.Surjective (M p) := Gaussian.onto (fn_ p)
    obtain ⟨a,hit⟩ := ontoM y;refine ⟨T p a,?_⟩
    change outputMap (data p) (T p a)=y
    rw [matrix_link];change M p (lift_ p (T p a))=y;rw [←hit]
    have diff : lift_ p (T p a)-a∈ker (signature (C p) (T p)) := mem_ker.mpr (by rw [map_sub,sig];exact sub_self _)
    rwa [←eq_,mem_ker,map_sub,sub_eq_zero] at diff
  · intro x
    let y:=outputMap (data p) x
    let a : X (k_ p):=Triangular.inverse (ls p) y
    have same : M p a=M p (lift_ p x) :=
      (Triangular.right (ls p) (ordered (fn_ p) _) y).trans (DFunLike.congr_fun (matrix_link p) x)
    have diff : a-lift_ p x∈ker (M p) := mem_ker.mpr ((map_sub ..).trans (sub_eq_zero.mpr same))
    rw [eq_,mem_ker,map_sub,sub_eq_zero,sig] at diff
    rw [table];exact bit_eq (C:=C p) diff

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Recovered
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Recovered.exact
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Recovered.numbered_big


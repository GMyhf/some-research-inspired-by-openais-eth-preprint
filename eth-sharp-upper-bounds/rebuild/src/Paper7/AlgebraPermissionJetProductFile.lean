import Paper7.AlgebraPermissionJetProductCell
import Paper7.AlgebraPermissionCompanionPrint

/-! The full output array of the actual dense multiplication file.
The computation writes each coordinate once and preserves every
formerly live operand, coefficient, and completed output word. -/
namespace Paper7.PermissionJetProductFile
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision PermissionCoordinateGrid
  PermissionCoordinateMachine PermissionJetProductCell

def piece (w ell e a b t d idx:ℕ):List Row:=cellCode w ell e a b t d (idx/e) (idx%e)
def full (w ell e a b t d:ℕ):List Row:=(List.range (ell*e)).flatMap (piece w ell e a b t d)

theorem semantic (w ell e a b t d:ℕ) (he:0<e) (m:ℤ→Bool) (x y:ℕ→ℕ→Word w) (c:ℕ→ℕ→ℕ→Word w)
    (fit:fits w ell e a b t d) (ax:holds m ell e a x) (by_:holds m ell e b y) (tc:tableHolds m e t c):
    let out:=rows 0 m (full w ell e a b t d)
    (∀j:ℕ,j<d → out j=m j) ∧ holds out ell e d (fun q k=>value e q k x y c):=by
  let stage:=piece w ell e a b t d
  let val:=fun idx=>value e (idx/e) (idx%e) x y c
  have round (idx:ℕ) (hi:idx<ell*e) (b':ℤ→Bool) (old:∀j:ℕ,j<d → b' j=m j):
      let o:=rows 0 b' (stage idx)
      (∀j:ℕ,j<d+w*idx → o j=b' j) ∧ view o (d+w*idx) w=encode w (val idx):=by
    have hr:idx/e<ell:=(Nat.div_lt_iff_lt_mul he).mpr hi
    have hk:idx%e<e:=Nat.mod_lt _ he
    have addr:slot w d e (idx/e) (idx%e)=d+w*idx:=by
      unfold slot;rw [Nat.mul_comm (idx/e) e,Nat.div_add_mod]
    have got:=cell w ell e a b t d _ _ b' x y c hr hk fit (keep x m b' old fit.1 ax)
      (keep y m b' old fit.2.1 by_) (table_keep c m b' old fit.2.2 tc)
    dsimp only at got ⊢;rw [addr] at got;exact got
  obtain ⟨saved,all_⟩:=PermissionWordOutputs.scan w d (ell*e) m stage val round
  refine ⟨saved,?_⟩;intro q k hq hk
  obtain ⟨div,mod⟩:=PermissionCoordinateInput.digits q k e hk
  have out:=all_ (q*e+k) (address_lt _ _ _ _ hq hk)
  dsimp only [val] at out;rw [div,mod] at out;exact out

theorem rectangular (w ell e a b t d:ℕ):full w ell e a b t d=
    (List.range ell).flatMap (fun q=>(List.range e).flatMap (cellCode w ell e a b t d q)):=by
  unfold full;rw [←PermissionCompanionPrint.rect ell e,List.flatMap_assoc]
  apply congrArg (fun f=>(List.range ell).flatMap f);funext q
  rw [List.flatMap_map];apply PermissionCompanionPrint.list_eq;intro k hk
  obtain ⟨div,mod⟩:=PermissionCoordinateInput.digits q k e (List.mem_range.mp hk)
  simp only [piece,div,mod]

#print axioms semantic
#print axioms rectangular
end Paper7.PermissionJetProductFile

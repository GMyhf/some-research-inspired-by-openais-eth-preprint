import Paper7.BackdoorPhysicalBranch
import Paper7.BackdoorPhysicalDigit

namespace Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan
open Logic CircuitBlocks.Boundary CircuitBlocks.Boundary.Source CircuitBlocks.Boundary.BlockEntry
open NativeBinary CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand

def accepted (F:File k) (G:Command k) (c:Coords k):Formula k:=both (chosen F c) (permit G c)
def survives (F:File k) (G:Command k):Formula k:=
  either (negative (has F)) (cube F.N (accepted F.up.up.up G.up.up.up (face k)))
def keepBit (F:File k) (G:Command k) (x:Term k):Formula k:=
  either (lineBit F.mask x) (cube F.N (both (accepted F.up.up.up G.up.up.up (face k)) (target G.up.up.up (face k) x.up.up.up)))

theorem accepted_test {F:File k} {G:Command k} {L:Input n r} {A B:Support n} {d:Fin 3}
    (R:Read F v m D L B) (H:Ready G v m D A d) (c:Coords k) (t:Triple n) (ix:Names c v t):
    Test (accepted F G c) v m D (firstOpen L B=some t ∧ t.at_ d∈A):=(chosen_test R c t ix).both (permit_test H c t ix)

theorem survives_test {F:File k} {G:Command k} {L:Input n r} {A B:Support n} {d:Fin 3}
    (R:Read F v m D L B) (H:Ready G v m D A d):Test (survives F G) v m D (allowedAt L A B d=true):=by
  let e:=cube_test F.N _ v m D R.nval (P:=fun t=>firstOpen L B=some t ∧ t.at_ d∈A) (fun t=>
    accepted_test (((R.up t.first_.val).up t.second.val).up t.third.val) (((H.up t.first_.val).up t.second.val).up t.third.val) _ t (face_names v t))
  exact ((has_test R).negative.either e).congr (permit_iff L A B d).symm

theorem keep_test {F:File k} {G:Command k} {L:Input n r} {A B:Support n} {d:Fin 3}
    (R:Read F v m D L B) (H:Ready G v m D A d) (x:Term k) (i:Fin n) (ix:x.eval v=i.val):
    Test (keepBit F G x) v m D (i∈nextSet L A B d):=by
  let e:=cube_test F.N _ v m D R.nval (P:=fun t=>(firstOpen L B=some t ∧ t.at_ d∈A) ∧ t.at_ d=i) (fun t=>
    let R':= ((R.up t.first_.val).up t.second.val).up t.third.val
    let H':= ((H.up t.first_.val).up t.second.val).up t.third.val
    (accepted_test R' H' _ t (face_names v t)).both (target_test H' _ t (face_names v t) x.up.up.up i
      (by simpa only [site,Term.lifted] using ix)))
  exact ((reading R x i ix).either e).congr (inserted_iff L A B d i).symm

def field (s:State n) (i:ℕ):Bool:=if i=0 then s.1 else memAt s.2 (i-1)
def newField (F:File k) (G:Command k) (live i:Term k):Formula k:=
  whenEq i (.constant 0) (both (.bit live) (survives F G)) (keepBit F G (i.minus (.constant 1)))

theorem new_field {F:File k} {G:Command k} {L:Input n r} {A:Support n} {s:State n} {d:Fin 3}
    (R:Read F v m D L s.2) (H:Ready G v m D A d) (live i:Term k) (small:live.eval v<D) (lbit:m (live.eval v)=s.1) (bound:i.eval v<n+1):
    (newField F G live i).Yields v m D (field (step L A d s) (i.eval v)):=by
  apply branch_yields
  · intro zero;change i.eval v=0 at zero
    have yes:=(Test.of_bit (bit_yields live v m small lbit)).both (survives_test R H)
    exact yes.bit (by rw [field,if_pos zero];simp only [step,Bool.and_eq_true])
  · intro nonzero;change i.eval v≠0 at nonzero
    let x:Fin n:=⟨i.eval v-1,by omega⟩
    have y:=keep_test R H (i.minus (.constant 1)) x rfl
    apply y.bit;rw [field,if_neg nonzero]
    change memAt (nextSet L A s.2 d) x.val=true ↔ x∈nextSet L A s.2 d;rw [mem_at,decide_eq_true_eq]

end Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan.new_field
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan.keep_test

import Paper7.NativeDfsMicrocode
import Paper7.NativeDfsBankBounds

/-! The abstract frame cursor runs on the ordinary replay machine.
The same finite transition code is printed only once. Limb zero is
the physical halt flag and all live rows are recoverable from RAM. -/
namespace Paper7.NativeDfsBudget.Hardware
open Bank Micro NativeDfsControl WordSimulation.MultiTape CounterCode.Stmt.Emitter Flat Interpreter BooleanTree
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

def body:Family 2:=cycle volume rule
def Represents (q:ℕ) (ws:List ℕ) (ss:List Slot) (ram:ℤ→Bool):Prop:=
  ∀a,size q>a→(ram a=true ↔ image q ws ss a)

theorem one {q:ℕ} {ws:List ℕ} {ss:List Slot} (ok:Fits q ws ss) {ram:ℤ→Bool}
    (rep:Represents q ws ss ram):
    Represents q ws (stackStep ws ss) (rows 0 ram (body.rows (env ws.length q))):=by
  intro a ha
  let i:Fin (volume.eval (env ws.length q)):=⟨a,by rwa [volume_eval]⟩
  have step_:=update volume rule (env ws.length q) ram i
  have bits:readAt (size q) ram=image q ws ss:=by
    funext j;apply propext
    constructor
    · rintro ⟨hj,hj'⟩;exact (rep j hj).mp hj'
    · intro yes;have small:=floor_bound ok yes;exact ⟨small,(rep j small).mpr yes⟩
  exact step_.trans ((rule_value ws.length q a ram _).trans (by rw [volume_eval,bits,executed ok]))

theorem iter {q:ℕ} {ws:List ℕ} {ss:List Slot} (ok:Fits q ws ss) {ram:ℤ→Bool} (rep:Represents q ws ss ram) (t:ℕ):
    Represents q ws ((stackStep ws)^[t] ss) (iterateRows (body.rows (env ws.length q)) ram t):=by
  induction t with
  | zero=>exact rep
  | succ t ih=>rw [Function.iterate_succ_apply',iterateRows];exact one (iter_fits ok t) ih

theorem stopped {q:ℕ} {ws:List ℕ} {ss:List Slot} (ok:Fits q ws ss) {ram:ℤ→Bool}
    (rep:Represents q ws ss ram):ram 0=true ↔ ss=[]:=by
  have pos:0<q:=by have h:=ok.1;omega
  have floor_:0<size q:=by
    have lo:q≤base q:=Nat.le_add_right _ _
    have hi:base q≤size q:=Nat.le_add_right _ _
    omega
  have flag:=rep 0 floor_
  rw [height ok pos] at flag
  exact flag.trans ((eq_comm (a:=0) (b:=ss.length)).trans List.length_eq_zero_iff)

theorem run_original:∃C e:ℕ,∀(ws:List ℕ) (p m q:ℕ),Fits q ws (pushRoot p m)→
    ∀ram:ℤ→Bool,Represents q ws (pushRoot p m) ram→
    ∃j≤traffic ws p m,∃t,t≤(traffic ws p m+1)*(C*(q+1)^e) ∧
      Outcome body (env ws.length q) ram t (C*(q+1)^e) (iterateRows (body.rows (env ws.length q)) ram j) ∧
      (stackStep ws)^[j] (pushRoot p m)=[] ∧
      ∀z≤j,Represents q ws ((stackStep ws)^[z] (pushRoot p m)) (iterateRows (body.rows (env ws.length q)) ram z):=by
  obtain ⟨C,e,physical_⟩:=uniform body
  refine ⟨C,e,?_⟩;intro ws p m q ok ram input
  obtain ⟨p',upper,more,finish⟩:=first_stop ws p m
  have marks (i:ℕ):iterateRows (body.rows (env ws.length q)) ram i 0=true ↔
      (stackStep ws)^[i] (pushRoot p m)=[]:=stopped (iter_fits ok i) (iter ok input i)
  have at0:ram 0=false:=by
    apply Bool.eq_false_iff.mpr
    intro yes;exact more 0 (by omega) ((marks 0).mp yes)
  have bnd (i:Fin 2):env ws.length q i≤q:=by
    have h:=ok.1;fin_cases i <;>dsimp [env] <;>omega
  obtain ⟨t,fee,answer⟩:=physical_ _ q bnd p' ram at0
    (fun i hi=>Bool.eq_false_iff.mpr (fun live_=>more (i+1) (by omega) ((marks _).mp live_))) ((marks _).mpr finish)
  exact ⟨p'+1,upper,t, fee.trans (Nat.mul_le_mul_right _ (by omega)), answer,finish,fun z _=>iter ok input z⟩

end Paper7.NativeDfsBudget.Hardware
#print axioms Paper7.NativeDfsBudget.Hardware.run_original

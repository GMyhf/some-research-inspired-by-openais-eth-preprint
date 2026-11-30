import Paper7.NativeDfsExtensionVisitPlan
import Paper7.NativeDfsMeteredCursor
/-! Every tested cursor position, including skips, and every actual return
has the original geometric call charge. The loop stops at its first empty
bank, independently of arithmetic data. -/
noncomputable section
namespace Paper7.NativeDfsExtension.Contour
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile
open NativeDfsActive.Meter (Rule Run Block cursorRate)
open NativeDfsActive (wrap)
open NativeDfsActive.Control (prefixValue prefix_prod)
open Physical
structure CursorSteps (op:Rule) (v:VisitPlan) (tail:Files.Word) (vs:v.Pick→Fin 64→v.R):Prop where
  decision (i:ℕ) (small:i≤v.bank.end_):let r:=v.cursor (fun a=>prefixValue (vs a) 64) tail i
    op (wrap .cursor r.source) r.event
  product (i:ℕ) (small:i<v.bank.end_) (hit:(Bank.Position.mk v.bank i).yielded=true):
    let r:=v.cursor (fun a=>prefixValue (vs a) 64) tail i
    GroupSteps op (v.ticket (v.select_ i hit)) r.pending (vs (v.select_ i hit))
  addition (i:ℕ) (small:i<v.bank.end_) (hit:(Bank.Position.mk v.bank i).yielded=true):
    let r:=v.cursor (fun a=>prefixValue (vs a) 64) tail i
    let u:=Address.mk r (prefixValue (R:=v.R) (vs (v.select_ i hit)) 64)
    op (wrap .addressDone u.source) u.event
attribute [local irreducible] NativeDfsActive.NodePoint.bank NativeDfsBudget.Masked.Runtime.Cursor.Frame.bytes NativeDfsBudget.Masked.Runtime.Cursor.Frame.after
set_option maxRecDepth 1800 in
set_option maxHeartbeats 650000 in
theorem cursorLoop (op:Rule) (v:VisitPlan) (first_:v.visit.q.g=0) (tail:Files.Word) (vs:v.Pick→Fin 64→v.R)
    (n d:ℕ) (local_:CursorSteps op v tail vs) (children:∀a:v.Pick,∀g:Fin 64,
      Run op (wrap .node (childSource (v.ticket a) g)) (Leaf.block v.use (vs a g)) n d)
    (N:ℕ) (bound:N≤v.bank.end_) (stopped:v.bank.slots N=[]) (early:∀j<N,v.bank.slots j≠[])
    (i:ℕ) (hi:i≤N):let val:=fun a=>prefixValue (vs a) 64
    Block op (wrap .cursor (v.cursor val tail i).source) (v.done_ (v.acc val N) tail)
      ((N-i)*cursorRate n+1) (d+1):=by
  let val:=fun a=>prefixValue (vs a) 64;let r:=v.cursor val tail i
  have step:op (wrap .cursor r.source) r.event:=local_.decision i (hi.trans bound)
  by_cases last_:i=N
  · subst i;have stop:r.c.halt=true:=(NativeDfsBudget.Masked.Runtime.Cursor.stopped v.bank N).mpr stopped
    rw [Physical.Cursor.event,stop,if_pos rfl] at step
    exact (Block.advance step).weaken (by omega) (Nat.zero_le _)
  · have lt:i<N:=by omega
    have stop:r.c.halt=false:=Bool.eq_false_iff.mpr (fun yes=>early i lt ((NativeDfsBudget.Masked.Runtime.Cursor.stopped v.bank i).mp yes))
    rw [Physical.Cursor.event,stop] at step;simp only [Bool.false_eq_true,if_false] at step
    have next:=cursorLoop op v first_ tail vs n d local_ children N bound stopped early (i+1) (by omega)
    have fee:(N-i)*cursorRate n=cursorRate n+(N-(i+1))*cursorRate n:=by
      rw [show N-i=1+(N-(i+1)) by omega,Nat.add_mul,Nat.one_mul]
    cases hit:r.c.yielded with
    | false=>
      rw [hit,if_neg (by decide:false≠true)] at step
      have sum_:=v.skip val i hit
      have same:(v.cursor val tail (i+1)).source=Files.pair v.profile.bytes (r.payload (CircuitLanguages.Fields.bits r.c.resume)):=by
        change Files.pair _ (Files.pair v.visit.file (Files.pair _ (Files.pair (Leaf.block v.use (v.acc val (i+1))) _)))=_
        rw [sum_];rfl
      change Block op (wrap .cursor (v.cursor val tail (i+1)).source) _ _ _ at next
      rw [same] at next
      have one:1≤cursorRate n:=by unfold cursorRate;omega
      exact ((Block.advance step).join next).weaken (by rw [fee];omega) (by omega)
    | true=>
      rw [hit,if_pos rfl] at step
      let a:=v.select_ i hit;let z:=v.ticket a
      have loop:=groups op z r.pending (vs a) n d (local_.product i (lt.trans_le bound) hit) (children a) 0 (by decide)
      have start:=v.first first_ i hit val tail
      change Files.pair v.profile.bytes r.group=(groupFrame z 0 (prefixValue (vs a) 0) r.pending).source at start
      change Block op (wrap .group (groupFrame z 0 (prefixValue (vs a) 0) r.pending).source) _ _ _ at loop
      rw [←start] at loop
      let u:Address:=⟨r,val a⟩
      have joined:op (wrap .addressDone u.source) (.advance (wrap .cursor u.next.source)):=local_.addition i (lt.trans_le bound) hit
      have same:u.next.source=(v.cursor val tail (i+1)).source:=by
        have sum_:=v.hit val i hit
        change Files.pair _ (Files.pair v.visit.file (Files.pair _ (Files.pair (Leaf.block v.use (v.acc val i+val a)) _)))=
          Files.pair _ (Files.pair v.visit.file (Files.pair _ (Files.pair (Leaf.block v.use (v.acc val (i+1))) _)))
        rw [sum_];rfl
      rw [same] at joined
      exact ((((Block.advance step).join loop).join (Block.advance joined)).join next).weaken (by rw [fee];unfold cursorRate;omega) (by omega)
termination_by N-i

theorem cursor (op:Rule) (v:VisitPlan) (first_:v.visit.q.g=0) (tail:Files.Word) (vs:v.Pick→Fin 64→v.R)
    (n d:ℕ) (local_:CursorSteps op v tail vs) (children:∀a:v.Pick,∀g:Fin 64,
      Run op (wrap .node (childSource (v.ticket a) g)) (Leaf.block v.use (vs a g)) n d):
    Block op (wrap .cursor (Physical.Cursor.mk v.profile v.visit v.positive 0 (0:v.R) tail).source)
      (v.done_ (probeValue v.profile v.visit vs) tail) (v.bank.end_*cursorRate n+1) (d+1):=by
  let f:=v.bank;let val:=fun a=>prefixValue (vs a) 64
  obtain ⟨N,bound,stop,early,eqn⟩:=NativeDfsBudget.Masked.Runtime.Cursor.original_sum f val
  have steps:=cursorLoop op v first_ tail vs n d local_ children N bound stop early 0 (Nat.zero_le _)
  have result:v.acc val N=probeValue v.profile v.visit vs:=by apply eqn.trans;apply Finset.sum_congr rfl;intro a _;exact prefix_prod _
  change Block op _ (v.done_ (v.acc val N) tail) _ _ at steps
  rw [result] at steps
  exact steps.weaken (by simpa only [Nat.sub_zero] using Nat.add_le_add_right (Nat.mul_le_mul_right (cursorRate n) bound) 1) le_rfl
end Paper7.NativeDfsExtension.Contour

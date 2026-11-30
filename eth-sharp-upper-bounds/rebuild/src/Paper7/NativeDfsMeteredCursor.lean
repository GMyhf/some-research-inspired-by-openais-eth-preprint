import Paper7.NativeDfsMeteredGroups
/-! The measured cursor counts every physical decision, including
non-yielding prefixes, and the additions and sixty-four child calls
on each yielded address. The saved caller is charged once. -/
noncomputable section
namespace Paper7.NativeDfsActive.Meter
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile Control NativeDfsLeaf.RingFiles
open NativeDfsBudget.Masked.Runtime

structure CursorSteps (op:Rule) (v:Visit) (pos:0<v.w) (tail:Word) (vs:Pick v→Fin 64→Work v):Prop where
  decision (i:ℕ) (small:i≤v.point.bank.end_):let r:=cursorAt v (fun a=>prefixValue (vs a) 64) tail i
    op (wrap .cursor r.source) r.out
  product (i:ℕ) (small:i<v.point.bank.end_) (hit:(Cursor.Visit.mk v.point.bank i).yielded=true):
    let r:=cursorAt v (fun a=>prefixValue (vs a) 64) tail i
    GroupSteps op (yieldedTicket v pos i hit) r.pending (vs (Cursor.select_ v.point.bank i hit))
  addition (i:ℕ) (small:i<v.point.bank.end_) (hit:(Cursor.Visit.mk v.point.bank i).yielded=true):
    let r:=cursorAt v (fun a=>prefixValue (vs a) 64) tail i
    let u:=AddressReply.mk r (prefixValue (R:=Work v) (vs (Cursor.select_ v.point.bank i hit)) 64)
    op (wrap .addressDone u.source) (.advance (wrap .cursor u.next.source))

def cursorRate (child:ℕ):=64*(child+2)+2

attribute [local irreducible] PermissionModulusLift.lifted NodePoint.bank Cursor.Frame.bytes Cursor.Frame.after

set_option maxRecDepth 1800 in
set_option maxHeartbeats 650000 in
theorem cursorLoop (op:Rule) (v:Visit) (first_:v.q.g=0) (pos:0<v.w) (tail:Word) (vs:Pick v→Fin 64→Work v)
    (n d:ℕ) (local_:CursorSteps op v pos tail vs) (children:∀a:Pick v,∀g:Fin 64,
      Run op (wrap .node (groupChild (ticketFor v pos a) g).source) (block v.q.s.scale v.w v.ell (vs a g)) n d)
    (N:ℕ) (bound:N≤v.point.bank.end_) (stopped:v.point.bank.slots N=[]) (early:∀j<N,v.point.bank.slots j≠[])
    (i:ℕ) (hi:i≤N):let val:=fun a=>prefixValue (vs a) 64
    Block op (wrap .cursor (cursorAt v val tail i).source) (cursorDone v (accumulated v val N) tail)
      ((N-i)*cursorRate n+1) (d+1):=by
  let val:=fun a=>prefixValue (vs a) 64;let r:=cursorAt v val tail i
  have step:op (wrap .cursor r.source) r.out:=local_.decision i (hi.trans bound)
  by_cases last_:i=N
  · subst i;have stop:r.c.halt=true:=(Cursor.stopped v.point.bank N).mpr stopped
    rw [CursorState.out,stop,if_pos rfl] at step
    exact (Block.advance step).weaken (by omega) (Nat.zero_le _)
  · have lt:i<N:=by omega
    have stop:r.c.halt=false:=Bool.eq_false_iff.mpr (fun yes=>early i lt ((Cursor.stopped v.point.bank i).mp yes))
    rw [CursorState.out,stop] at step;simp only [Bool.false_eq_true,if_false] at step
    have next:=cursorLoop op v first_ pos tail vs n d local_ children N bound stopped early (i+1) (by omega)
    have fee:(N-i)*cursorRate n=cursorRate n+(N-(i+1))*cursorRate n:=by
      rw [show N-i=1+(N-(i+1)) by omega,Nat.add_mul,Nat.one_mul]
    cases hit:r.c.yielded with
    | false=>
      rw [hit,if_neg (by decide:false≠true)] at step
      have sum_:=accum_skip v val i hit
      have same:(cursorAt v val tail (i+1)).source=r.payload (CircuitLanguages.Fields.bits r.c.resume):=by
        change Files.pair v.file (Files.pair _ (Files.pair (v.word (accumulated v val (i+1))) _))=_
        rw [sum_];rfl
      change Block op (wrap .cursor (cursorAt v val tail (i+1)).source) _ _ _ at next
      rw [same] at next
      have one:1≤cursorRate n:=by unfold cursorRate;omega
      exact ((Block.advance step).join next).weaken (by rw [fee];omega) (by omega)
    | true=>
      rw [hit,if_pos rfl] at step
      let a:=Cursor.select_ v.point.bank i hit;let z:=yieldedTicket v pos i hit
      have loop:=groups op z r.pending (vs a) n d (local_.product i (lt.trans_le bound) hit) (children a) 0 (by decide)
      have start:=first_group v first_ pos i hit r rfl rfl
      change r.group=(groupFrame z 0 (prefixValue (vs a) 0) r.pending).source at start
      change Block op (wrap .group (groupFrame z 0 (prefixValue (vs a) 0) r.pending).source) _ _ _ at loop
      rw [←start] at loop
      let u:AddressReply:=⟨r,val a⟩
      have joined:op (wrap .addressDone u.source) (.advance (wrap .cursor u.next.source)):=local_.addition i (lt.trans_le bound) hit
      have same:u.next.source=(cursorAt v val tail (i+1)).source:=by
        have sum_:=accum_hit v val i hit
        change Files.pair v.file (Files.pair _ (Files.pair (v.word (accumulated v val i+val a)) _))=
          Files.pair v.file (Files.pair _ (Files.pair (v.word (accumulated v val (i+1))) _))
        rw [sum_];rfl
      rw [same] at joined
      exact ((((Block.advance step).join loop).join (Block.advance joined)).join next).weaken (by rw [fee];unfold cursorRate;omega) (by omega)
termination_by N-i

theorem cursor (op:Rule) (v:Visit) (first_:v.q.g=0) (pos:0<v.w) (tail:Word) (vs:Pick v→Fin 64→Work v)
    (n d:ℕ) (local_:CursorSteps op v pos tail vs) (children:∀a:Pick v,∀g:Fin 64,
      Run op (wrap .node (groupChild (ticketFor v pos a) g).source) (block v.q.s.scale v.w v.ell (vs a g)) n d):
    Block op (wrap .cursor (CursorState.mk v 0 (0:Work v) tail).source) (cursorDone v (probeValue v vs) tail)
      (v.point.bank.end_*cursorRate n+1) (d+1):=by
  let f:=v.point.bank;let val:=fun a=>prefixValue (vs a) 64
  obtain ⟨N,bound,stop,early,eqn⟩:=Cursor.original_sum f val
  have steps:=cursorLoop op v first_ pos tail vs n d local_ children N bound stop early 0 (Nat.zero_le _)
  have result:accumulated v val N=probeValue v vs:=by apply eqn.trans;apply Finset.sum_congr rfl;intro a _;exact prefix_prod _
  change Block op _ (cursorDone v (accumulated v val N) tail) _ _ at steps
  rw [result] at steps
  exact steps.weaken (by simpa only [Nat.sub_zero] using Nat.add_le_add_right (Nat.mul_le_mul_right (cursorRate n) bound) 1) le_rfl

end Paper7.NativeDfsActive.Meter
#print axioms Paper7.NativeDfsActive.Meter.cursor

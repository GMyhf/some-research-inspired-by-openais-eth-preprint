import Paper7.NativeDfsExtensionCursorRun
import Paper7.NativeDfsMeteredMesh
/-! The full returned words are collected at successive retained ordinals.
The original number of probes and address decisions controls this loop. -/
noncomputable section
namespace Paper7.NativeDfsExtension.Contour
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile
open NativeDfsActive (wrap)
open NativeDfsActive.Control (Probes Pick)
open NativeDfsActive.Meter (Rule Run Block probeRate cursorRate)
open Physical
structure ProbesPlan where
  field : BinaryProfile
  q : Probes
  room : q.N≤2^field.e
abbrev ProbesPlan.V (q:ProbesPlan) := Values q.field q.q
def ProbesPlan.visit (q:ProbesPlan) (j:Fin q.q.N):VisitPlan:=⟨q.field,q.q.visit j,q.q.pos,j.isLt.trans_le q.room⟩
def ProbesPlan.state (q:ProbesPlan) (v:q.V) (tail:Files.Word) (i:ℕ):Counter:=
  ⟨q.field,⟨q.q.node,i,samples q.field (q.q.node.sheet 7) i (sample q.field q.q v),tail⟩,q.q.pos⟩
def ProbesPlan.got (q:ProbesPlan) (vs:q.V) (j:ℕ) := data q.field.toProfile (sample q.field q.q vs j)
def ProbesPlan.done_ (q:ProbesPlan) (vs:q.V) (tail:Files.Word):=wrap .pointDone
  (Files.pair q.field.bytes (q.state vs tail q.q.N).geo.done_)
def ProbesPlan.back (q:ProbesPlan) (vs:q.V) (tail:Files.Word) (j:ℕ):Physical.ProbeReply :=
  ⟨q.field,⟨(q.state vs tail j).geo,q.got vs j⟩⟩
structure ProbeSteps (op:Rule) (q:ProbesPlan) (tail:Files.Word) (vs:q.V):Prop where
  test (i:ℕ) (h:i≤q.q.N):let p:=q.state vs tail i;op (wrap .probe p.source) p.event
  scan (j:Fin q.q.N):CursorSteps op (q.visit j) (q.state vs tail j.val).geo.saved (vs j)
  add_ (j:Fin q.q.N):let r:=q.back vs tail j.val
    op (wrap .probeDone r.source) r.event

theorem probes (op:Rule) (q:ProbesPlan) (tail:Files.Word) (vs:q.V) (n d top:ℕ)
    (limit:∀j:Fin q.q.N,(q.visit j).bank.end_≤top) (step:ProbeSteps op q tail vs)
    (children:∀j:Fin q.q.N,∀a:(q.visit j).Pick,∀g:Fin 64,Run op
      (wrap .node (childSource ((q.visit j).ticket a) g))
      (Leaf.block (q.visit j).use (vs j a g)) n d) (i:ℕ) (hi:i≤q.q.N):
    Block op (wrap .probe (q.state vs tail i).source) (q.done_ vs tail)
      ((q.q.N-i)*probeRate top n+1) (d+1):=by
  let p:=q.state vs tail i
  have test:op (wrap .probe p.source) p.event:=step.test i hi
  by_cases live:i<q.q.N
  · have lit:p.geo.j<p.geo.z.sheet 8:=live
    rw [Counter.event,if_pos lit] at test
    let j:Fin q.q.N:=⟨i,live⟩;let a:=q.visit j
    have work:=cursor op a rfl p.geo.saved (vs j) n d (step.scan j) (children j)
    let reply:=q.back vs tail i
    have eq:sample q.field q.q vs i=probeValue q.field a.visit (vs j):=dif_pos live
    have target:a.done_ (probeValue q.field a.visit (vs j)) p.geo.saved=wrap .probeDone reply.source:=by
      change _=wrap .probeDone (Files.pair q.field.bytes (Files.pair (data q.field.toProfile (sample q.field q.q vs i)) (Files.pair p.geo.z.dimensions p.geo.saved)));rw [eq];rfl
    change Block op (wrap .cursor (Files.pair q.field.bytes p.start)) (a.done_ (probeValue q.field a.visit (vs j)) p.geo.saved) _ _ at work
    rw [target] at work
    have add_:op (wrap .probeDone reply.source) reply.event:=step.add_ j
    have next:reply.geo.next=(q.state vs tail (i+1)).geo:=by
      unfold NativeDfsActive.ProbeReply.next ProbesPlan.state
      rw [partial_samples];rfl
    change op _ (.advance (wrap .probe (Files.pair q.field.bytes reply.geo.next.source))) at add_
    rw [next] at add_
    have rest:=probes op q tail vs n d top limit step children (i+1) (by omega)
    have charge:(q.q.N-i)*probeRate top n=probeRate top n+(q.q.N-(i+1))*probeRate top n:=by
      rw [show q.q.N-i=1+(q.q.N-(i+1)) by omega,Nat.add_mul,Nat.one_mul]
    have fits:=Nat.mul_le_mul_right (cursorRate n) (limit j)
    exact ((((Block.advance test).join work).join (Block.advance add_)).join rest).weaken
      (by rw [charge];unfold probeRate;change a.bank.end_*cursorRate n≤top*cursorRate n at fits;omega) (by omega)
  · have last:i=q.q.N:=by omega
    subst i;rw [Counter.event,if_neg (show ¬p.geo.j<p.geo.z.sheet 8 from live)] at test
    exact (Block.advance test).weaken (by omega) (Nat.zero_le _)
termination_by q.q.N-i
end Paper7.NativeDfsExtension.Contour

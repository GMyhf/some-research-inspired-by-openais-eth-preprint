import Paper7.NativeDfsStackPath
/-! Separated live-frame and depth bounds for a complete postorder
traversal. Descending adds one live parent; advancing and returning
to that parent consume no additional stack level. -/
namespace Paper7.NativeDfsControl.StackFile
open Files

def Evaluation.depth {takes:Word→Event→Prop} {c y:Word} (v:Evaluation takes c y):ℕ:=
  match v with
  | .returned _=>0
  | .advanced _ rest=>rest.depth
  | .descended _ child rest=>max (child.depth+1) rest.depth

def Evaluation.width {takes:Word→Event→Prop} {c y:Word} (v:Evaluation takes c y):ℕ:=
  match v with
  | .returned (q:=q) (y:=z) _=>max q.length (Event.complete z).code.length
  | .advanced (q:=q) (next:=v) _ rest=>max (max q.length (Event.advance v).code.length) rest.width
  | .descended (q:=q) (child:=c) (parent:=p) _ child rest=>
    max (max (max q.length (Event.descend c p).code.length) p.length) (max child.width rest.width)

def Safe (r:Response) (M D:ℕ):Prop:=r.caller.length≤M ∧ r.event.code.length≤M ∧ r.prior.length≤D ∧ (∀w∈r.prior,w.length≤M)

theorem Safe.raise {r:Response} {M d D:ℕ} (h:Safe r M d) (le:d≤D):Safe r M D:=
  ⟨h.1,h.2.1,h.2.2.1.trans le,h.2.2.2⟩

theorem Evaluation.storage {takes:Word→Event→Prop} {c y:Word} (v:Evaluation takes c y) (M:ℕ) (ss:List Word)
    (small:v.width≤M) (saved:∀w∈ss,w.length≤M):∀r∈v.events ss,Safe r M (ss.length+v.depth):=by
  induction v generalizing ss with
  | @returned q y h=>
    intro r hr;rcases List.mem_singleton.mp hr with rfl
    change max q.length (Event.complete y).code.length≤M at small
    exact ⟨(le_max_left ..).trans small,(le_max_right ..).trans small,le_rfl,saved⟩
  | @advanced q next y h tail ih=>
    intro r hr;rcases List.mem_cons.mp hr with rfl|mem
    · change max (max q.length (Event.advance next).code.length) tail.width≤M at small
      have local_:=((le_max_left ..).trans small : max q.length (Event.advance next).code.length≤M)
      exact ⟨(le_max_left ..).trans local_,(le_max_right ..).trans local_,Nat.le_add_right ..,saved⟩
    · exact ih ss ((le_max_right ..).trans small) saved r mem
  | @descended q child p arg y h c t ic ir=>
    intro r hr;rcases List.mem_cons.mp hr with rfl|both
    · have local_:max q.length (Event.descend child p).code.length≤M:=((le_max_left ..).trans (le_max_left ..)).trans small
      exact ⟨(le_max_left ..).trans local_,(le_max_right ..).trans local_,Nat.le_add_right ..,saved⟩
    · change max (max (max q.length (Event.descend child p).code.length) p.length) (max c.width t.width)≤M at small
      have a:=max_le_iff.mp small
      rcases List.mem_append.mp both with lc|rt
      · have keep:∀w∈p::ss,w.length≤M:=by
          intro w hw;rcases List.mem_cons.mp hw with rfl|in_;exact (le_max_right ..).trans a.1;exact saved w in_
        have live:=ic (p::ss) ((le_max_left ..).trans a.2) keep r lc
        apply live.raise
        change ss.length+1+c.depth≤ss.length+max (c.depth+1) t.depth
        omega
      · exact (ir ss ((le_max_right ..).trans a.2) saved r rt).raise (Nat.add_le_add_left (le_max_right ..) _)

theorem Evaluation.physical_extent {takes:Word→Event→Prop} {c y:Word} (v:Evaluation takes c y) (M:ℕ) (size:v.width≤M)
    (r:Response) (hr:r∈v.events []):
    (current r.caller r.prior).length≤(v.depth+1)*(2*M+2) ∧ r.event.code.length≤(v.depth+1)*(2*M+2):=by
  have good:=v.storage M [] size (fun w hw=>False.elim (List.not_mem_nil hw)) r hr
  have length:r.prior.length≤v.depth:=by simpa only [List.length_nil,Nat.zero_add] using good.2.2.1
  have occupied:=(bounded r.prior M good.2.2.2).trans (Nat.mul_le_mul_right _ length)
  have local_:=good.1;have issued_:=good.2.1
  change (false::pair r.caller (stack r.prior)).length≤_ ∧ _
  rw [List.length_cons,NativeDfsLeaf.Product.pair_size,Nat.add_mul,Nat.one_mul];constructor <;>omega
end Paper7.NativeDfsControl.StackFile
#print axioms Paper7.NativeDfsControl.StackFile.Evaluation.physical_extent

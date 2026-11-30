import Paper7.AlgebraBridgeOrdinaryCoreFrame
import Paper7.AlgebraBridgeOrdinaryFrameBounds

/-! Every physically occupied plan file has polynomial length in the
original graph, including merged request matrices. Unknown vertices
are counted once, so their total size controls all intermediate files. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary.CorePlan
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile
open PermissionBridgeQuery (Plan Query arity)

theorem query_size (p:Query):(CoreQuery.raw p).length≤12*(p.n+1)^2:=by
  simp only [CoreQuery.raw,CoreQuery.arc,ArcQuery.raw,
    NativeDfsLeaf.Product.pair_size,GraphFile.size,CoreQuery.graph,
    tally,List.length_replicate]
  have a:=p.start.isLt
  have b:=p.last.isLt
  nlinarith

theorem word_size (N:ℕ) (p:Plan) (bound:arity p≤N):(word N p).length≤20*(N+1)^2:=by
  rcases p with ⟨f,r⟩
  cases r with
  | none=>
    simp only [word,requestWord,Option.isSome_none,Option.elim_none,
      NativeDfsLeaf.Product.pair_size,NativeBinary.encode_length,List.length_cons,List.length_nil]
    unfold width
    nlinarith
  | some q=>
    have hn:q.n≤N:=bound
    have len:=query_size q
    have sq:12*(q.n+1)^2≤12*(N+1)^2:=
      Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left (Nat.succ_le_succ hn) 2)
    simp only [word,requestWord,Option.isSome_some,Option.elim_some,
      NativeDfsLeaf.Product.pair_size,NativeBinary.encode_length,List.length_cons]
    unfold width
    nlinarith

theorem finish_arity (p:Endpoint) (v:Option ℕ):arity (finish p v)≤p.query.graph.n:=by
  cases v <;>simp only [finish,PermissionBridgeQuery.ask,PermissionBridgeQuery.known,arity,
    Option.elim_some,Option.elim_none,query,Nat.le_refl,Nat.zero_le]

def frameCap (N:ℕ):ℕ:=1000*(N+1)^2

theorem product_parent_size (N:ℕ) (p:Plan) (h:arity p≤N):
    (parentProduct N p).length≤24*(N+1)^2:=by
  have bound:=word_size N p h
  simp only [parentProduct,List.length_cons,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate]
  nlinarith

theorem complete_size (N:ℕ) (p:Plan) (h:arity p≤N):
    (Event.complete (word N p)).code.length≤frameCap N:=by
  have bound:=word_size N p h
  have pos:0<(N+1)^2:=by positivity
  simp only [Event.code,List.length_cons,frameCap]
  omega

def Frame.total:Frame→ℕ
  | .inl p=>p.total
  | .inr (.inl p)=>p.1.total
  | .inr (.inr p)=>p.total
def Frame.Bounded:Frame→Prop
  | .inl _=>True
  | .inr (.inl p)=>arity p.2≤p.1.total
  | .inr (.inr p)=>arity p.left+arity p.right≤p.total

theorem frame_sizes (f:Frame) (valid:f.Bounded):
    f.raw.length≤frameCap f.total ∧ f.event.code.length≤frameCap f.total:=by
  rcases f with p|p
  · change (fresh p).length≤frameCap p.total ∧ (stepEvent p p.inspect).code.length≤frameCap p.total
    refine ⟨(fresh_size p).trans (by unfold frameCap;omega),?_⟩
    cases h:p.inspect with
    | finish v=>exact complete_size p.total (finish p v) ((finish_arity p v).trans p.bounded)
    | fork l r=>
      obtain ⟨hl,hr,_,_,_,_⟩:=p.fork_contract l r h
      have ls:=fresh_size l
      have rs:=fresh_size r
      rw [hl] at ls
      rw [hr] at rs
      change (false::true::pair (fresh l) (fresh r)).length≤_
      simp only [List.length_cons,NativeDfsLeaf.Product.pair_size,frameCap]
      nlinarith
  · rcases p with ⟨r,v⟩|p
    · change (nextRaw (r,v)).length≤frameCap r.total ∧ (nextEvent (r,v)).code.length≤frameCap r.total
      have child:=fresh_size r
      have value:=word_size r.total v valid
      have parent:=product_parent_size r.total v valid
      have pos:0<(r.total+1)^2:=by positivity
      simp only [nextRaw,resume,nextEvent,Event.code,List.length_cons,
        NativeDfsLeaf.Product.pair_size,frameCap]
      constructor <;>omega
    · change (joinRaw p).length≤frameCap p.total ∧ (joinEvent p).code.length≤frameCap p.total
      have h:arity p.left+arity p.right≤p.total:=valid
      have parent:=product_parent_size p.total p.left (by omega)
      have value:=word_size p.total p.right (by omega)
      have pos:0<(p.total+1)^2:=by positivity
      refine ⟨?_,complete_size p.total (PermissionBridgeQuery.merge p.left p.right) ?_⟩
      · simp only [joinRaw,resume,List.length_cons,NativeDfsLeaf.Product.pair_size,frameCap]
        omega
      · rw [PermissionBridgeQuery.merge_arity]
        exact h

def Allowed (N:ℕ) (s:Word) (e:Event):Prop:=Takes s e ∧ s.length≤frameCap N ∧ e.code.length≤frameCap N

theorem frame_allowed (p:Frame) (h:p.Bounded):Allowed p.total p.raw p.event:=⟨⟨p,rfl,rfl⟩,frame_sizes p h⟩

theorem evaluation_width {N:ℕ} {x y:Word} (v:Evaluation (Allowed N) x y):v.width≤frameCap N:=by
  induction v with
  | returned h=>exact max_le h.2.1 h.2.2
  | advanced h _ ih=>exact max_le (max_le h.2.1 h.2.2) ih
  | @descended q c p a y h _ _ il ir=>
    have bound:=h.2.2
    change (false::true::pair c p).length≤frameCap N at bound
    rw [List.length_cons,List.length_cons,NativeDfsLeaf.Product.pair_size] at bound
    exact max_le (max_le (max_le h.2.1 h.2.2) (by omega)) (max_le il ir)

end Paper7.PermissionBridgeOrdinary.CorePlan
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.word_size
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.frame_sizes

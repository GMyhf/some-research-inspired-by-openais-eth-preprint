import Paper7.AlgebraBridgeOrdinaryFrame

/-! Uniform occupied-file bounds at every real recursive instruction.
All matrices are induced subgraphs of the original N-vertex graph;
all returned numbers use the same genuine polynomial binary width. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile

def frameCap (N:ℕ):ℕ:=100*(N+1)^2

theorem Endpoint.positive (p:Endpoint):0<p.query.graph.n:=by
  have h:=p.query.first.isLt
  omega

theorem Endpoint.raw_size (p:Endpoint):p.raw.length≤16*(p.total+1)^2:=by
  simp only [Endpoint.raw,ArcQuery.raw,NativeDfsLeaf.Product.pair_size,GraphFile.size,
    tally,List.length_replicate]
  have hn:=p.bounded
  have ha:=p.query.first.isLt
  have hd:=p.query.second.isLt
  have sq:=Nat.mul_self_le_mul_self hn
  nlinarith

theorem Endpoint.total_le_raw (p:Endpoint):p.total≤p.raw.length:=by
  simp only [Endpoint.raw,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate]
  omega

theorem fresh_size (p:Endpoint):(fresh p).length≤17*(p.total+1)^2:=by
  have h:=p.raw_size
  have pos:0<(p.total+1)^2:=by positivity
  simp only [fresh,List.length_cons]
  omega

theorem reply_size (N:ℕ) (v:Option ℕ):(reply (width N) v).length≤4*(N+1)^2:=by
  rw [reply_length]
  unfold width
  nlinarith

theorem product_parent_size (N:ℕ) (v:Option ℕ):(parentProduct N v).length≤8*(N+1)^2:=by
  have h:=reply_size N v
  simp only [parentProduct,List.length_cons,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate]
  nlinarith

theorem complete_size (N:ℕ) (v:Option ℕ):(Event.complete (reply (width N) v)).code.length≤frameCap N:=by
  have h:=reply_size N v
  have pos:0<(N+1)^2:=by positivity
  simp only [Event.code,List.length_cons,frameCap]
  omega

def Frame.total:Frame→ℕ
  | .inl p=>p.total
  | .inr (.inl p)=>p.1.total
  | .inr (.inr p)=>p.total

theorem frame_sizes (f:Frame):f.raw.length≤frameCap f.total ∧ f.event.code.length≤frameCap f.total:=by
  rcases f with p|p
  · change (fresh p).length≤frameCap p.total ∧ (actionEvent p.total p.inspect).code.length≤frameCap p.total
    refine ⟨(fresh_size p).trans (by unfold frameCap;omega),?_⟩
    cases h:p.inspect with
    | finish v=>exact complete_size p.total v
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
      have value:=reply_size r.total v
      have parent:=product_parent_size r.total v
      have pos:0<(r.total+1)^2:=by positivity
      simp only [nextRaw,resume,nextEvent,Event.code,List.length_cons,
        NativeDfsLeaf.Product.pair_size,frameCap]
      constructor <;>omega
    · change (joinRaw p).length≤frameCap p.total ∧ (joinEvent p).code.length≤frameCap p.total
      have parent:=product_parent_size p.total p.left
      have value:=reply_size p.total p.right
      have pos:0<(p.total+1)^2:=by positivity
      refine ⟨?_,complete_size p.total (multiply p.left p.right)⟩
      simp only [joinRaw,resume,List.length_cons,NativeDfsLeaf.Product.pair_size,frameCap]
      omega

def Allowed (N:ℕ) (s:Word) (e:Event):Prop:=Takes s e ∧ s.length≤frameCap N ∧ e.code.length≤frameCap N

theorem frame_allowed (p:Frame):Allowed p.total p.raw p.event:=⟨⟨p,rfl,rfl⟩,frame_sizes p⟩

theorem evaluation_width {N:ℕ} {x y:Word} (v:Evaluation (Allowed N) x y):v.width≤frameCap N:=by
  induction v with
  | returned h=>exact max_le h.2.1 h.2.2
  | advanced h _ ih=>exact max_le (max_le h.2.1 h.2.2) ih
  | @descended q c p a y h _ _ il ir=>
    have bound:=h.2.2
    change (false::true::pair c p).length≤frameCap N at bound
    rw [List.length_cons,List.length_cons,NativeDfsLeaf.Product.pair_size] at bound
    exact max_le (max_le (max_le h.2.1 h.2.2) (by omega)) (max_le il ir)

end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.frame_sizes
#print axioms Paper7.PermissionBridgeOrdinary.evaluation_width

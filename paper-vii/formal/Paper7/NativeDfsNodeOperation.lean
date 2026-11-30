import Paper7.NativeDfsFrameDevice
import Paper7.NativeDfsFrameEnvelope
import Paper7.NativeDfsRootedLeaf
/-! At node entry the actual source predicate tests the current edge
count, size-to-degree ratio and threshold. The selected active branch
opens the genuine mesh and the other branch runs the original direct
leaf on the derived incidence file and tags its complete answer. -/
noncomputable section
namespace Paper7.NativeDfsActive.Control
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open NativeDfsLeaf NativeDfsSchedule CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def ordinaryInput (r:Rooted):Prop:=0<r.node.delta ∧ r.node.delta≤r.node.scale
def keeps (L:ℕ) (r:Rooted):Bool:=Cut.keeps L r.node.graph.E r.node.scale r.node.delta

def beginEvent (p:Parent):Event:=.advance (wrap .mesh (Sweep.mk p p.order []).source)

theorem decision (L:ℕ) (hL:0<L):
    Prints (Rooted.source∘Subtype.val (p:=ordinaryInput))
      (fun r=>keeps L r.val::r.val.source):=by
  let src:=Rooted.source∘Subtype.val (p:=ordinaryInput)
  have flag:=Rooted.selection L hL ordinaryInput (fun _ h=>h.1) (fun _ h=>h.2)
  exact (flag.append (copy src)).congr (fun _=>rfl)

structure LeafResult where
  r:Rooted
  out:Word

theorem directCall (leaf:Routine):∃Q:Routine,∃C e:ℕ,∀v:LeafResult,∀t W,
    leaf.takes v.r.leaf.source v.out t W→let P:=C*(v.r.source.length+v.out.length+1)^e
    ∃u≤P+t,Q.takes v.r.source (Event.complete v.out).code u (P+W):=by
  let src:=Rooted.source ∘ LeafResult.r
  let answer:=LeafResult.out
  have before:=Rooted.sourceFile.reindex LeafResult.r
  have after_:Prints (fun v:LeafResult=>Files.pair (answer v) (src v)) (fun v=>(Event.complete v.out).code):=
    (fst_ answer src).tag true
  obtain ⟨Z,o,C,e,run_⟩:=callback before after_ leaf.device leaf.out
  exact ⟨⟨Z,o⟩,C,e,run_⟩

inductive NodeOp (L:ℕ) (leaf:Routine):Rooted→Event→ℕ→ℕ→Prop
  | ended (r:Rooted) (input:ordinaryInput r) (hit:keeps L r=false) (word:Word) (t W:ℕ)
      (exec:leaf.takes r.leaf.source word t W):NodeOp L leaf r (.complete word) t W
  | entered (r:Rooted) (input:ordinaryInput r) (hit:keeps L r=true) (p:Parent)
      (source:r.source=p.rooted):NodeOp L leaf r (beginEvent p) 0 0

theorem node_operation (L:ℕ) (hL:0<L) (leaf:Routine):∃node:Routine,∃C e:ℕ,
    ∀{r evt t W},NodeOp L leaf r evt t W→let P:=C*(r.source.length+evt.code.length+1)^e
    ∃u≤P+t,node.takes r.source evt.code u (P+W):=by
  obtain ⟨direct,A,a,done_⟩:=directCall leaf
  obtain ⟨M,m,B,b,enter⟩:=Sweep.begin_.computes
  let mesh:Routine:=⟨M,m⟩
  obtain ⟨selected,H,h,pick⟩:=marked direct mesh
  obtain ⟨Z,o,J,j,load⟩:=forward (decision L hL) selected.device selected.out
  have fee:PolyBound (fun n=>A*(n+1)^a+B*(n+1)^b+H*(n+1)^h+J*(n+1)^j+1):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,pays⟩:=fee
  refine ⟨⟨Z,o⟩,C,e,?_⟩;intro r evt t W act
  let n:=r.source.length+evt.code.length
  let P:=C*(n+1)^e
  have total:A*(n+1)^a+B*(n+1)^b+H*(n+1)^h+J*(n+1)^j+1≤P:=pays n
  have len:r.source.length≤n:=Nat.le_add_right ..
  have mono (K k:ℕ):K*(r.source.length+1)^k≤K*(n+1)^k:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right len 1) _)
  have hl:=mono H h;have jl:=mono J j;have bl:=mono B b
  have okay:ordinaryInput r:=by cases act with | ended h _ _ _ _ _=>exact h | entered h _ _ _=>exact h
  let R:Subtype ordinaryInput:=⟨r,okay⟩
  have route:∃u≤A*(n+1)^a+B*(n+1)^b+t, (if keeps L r then mesh else direct).takes r.source evt.code u (A*(n+1)^a+B*(n+1)^b+W):=by
    cases act with
    | ended input hit word t W exec=>
      obtain ⟨u,hu,ret⟩:=done_ ⟨r,word⟩ _ _ exec
      rw [hit,if_neg (by decide:false≠true)]
      have more:r.source.length+word.length≤r.source.length+(Event.complete word).code.length:=Nat.add_le_add_left (Nat.le_succ _) _
      have paid:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right more 1) a)
      have price:A*(r.source.length+word.length+1)^a≤A*(n+1)^a:=paid
      have both:A*(r.source.length+word.length+1)^a≤A*(n+1)^a+B*(n+1)^b:=price.trans (Nat.le_add_right ..)
      exact ⟨u,hu.trans (Nat.add_le_add_right both t),space_mono ret (Nat.add_le_add_right both W)⟩
    | entered input hit p eq=>
      obtain ⟨u,hu,out⟩:=enter p
      rw [hit,if_pos rfl]
      rw [←eq] at hu out
      exact ⟨u,by omega,space_mono out (by omega)⟩
  obtain ⟨u,hu,ran⟩:=route
  obtain ⟨v,hv,called⟩:=pick (keeps L r) r.source evt.code u (A*(n+1)^a+B*(n+1)^b+W) ran
  obtain ⟨w,hw,final⟩:=load R (Fields.word evt.code) v _ called
  change w≤J*(r.source.length+1)^j+1+v at hw
  exact ⟨w,by change w≤P+t;omega,space_mono final (by change max (J*(r.source.length+1)^j) (H*(r.source.length+1)^h+(A*(n+1)^a+B*(n+1)^b+W))≤P+W;omega)⟩
end Paper7.NativeDfsActive.Control
#print axioms Paper7.NativeDfsActive.Control.node_operation

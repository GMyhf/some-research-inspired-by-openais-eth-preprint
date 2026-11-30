import Paper7.NativeDfsExtensionFrame
import Paper7.NativeDfsExtensionPhases
import Paper7.NativeDfsNodeOperation
/-! The selected field passes through the real geometric cutoff. A leaf
builds its incidence request and invokes its paid machine; an internal node
opens the exact retained mesh in the same coefficient file. -/
noncomputable section
namespace Paper7.NativeDfsExtension.Physical
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open NativeDfsActive (Rooted Parent wrap Phase)
open NativeDfsActive.Control (ordinaryInput keeps)
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
abbrev ordinaryInput_ (r : Frame) := ordinaryInput r.rooted
abbrev keep_ (L : ℕ) (r : Frame) := keeps L r.rooted
def beginEvent (p : Begin) := Event.advance (wrap .mesh p.initial.source)
theorem selection (L : ℕ) (pos : 0<L) :
  Prints (Frame.file ∘ Subtype.val (p:=ordinaryInput_)) (fun r=>keep_ L r.val::r.val.file) := by
  let f:=fun r:Subtype ordinaryInput_=>(⟨r.val.rooted,r.property⟩:Subtype ordinaryInput)
  let src:=Frame.file ∘ Subtype.val (p:=ordinaryInput_)
  have signal:=Rooted.selection L pos ordinaryInput (fun _ h=>h.1) (fun _ h=>h.2)
  have eqn:Prints src (fun r=>[keep_ L r.val]):=(copy src).second.then_ (signal.reindex f)
  exact (eqn.append (copy src)).congr (fun _=>rfl)
structure LeafResult where
  r:Frame
  out:Word

theorem directCall (leaf:Routine):∃Q:Routine,∃C e:ℕ,∀v:LeafResult,∀t W,
    leaf.takes v.r.job.source v.out t W→let P:=C*(v.r.file.length+v.out.length+1)^e
    ∃u≤P+t,Q.takes v.r.file (Event.complete v.out).code u (P+W):=by
  let src:=Frame.file ∘ LeafResult.r
  let answer:=LeafResult.out
  have before:=Frame.leaf.reindex LeafResult.r
  have after_:Prints (fun v:LeafResult=>Files.pair (answer v) (src v)) (fun v=>(Event.complete v.out).code):=
    (fst_ answer src).tag true
  obtain ⟨Z,o,C,e,run_⟩:=callback before after_ leaf.device leaf.out
  exact ⟨⟨Z,o⟩,C,e,run_⟩

inductive NodeOp (L:ℕ) (leaf:Routine):Frame→Event→ℕ→ℕ→Prop
  | ended (r:Frame) (input:ordinaryInput_ r) (hit:keep_ L r=false) (word:Word) (t W:ℕ)
      (exec:leaf.takes r.job.source word t W):NodeOp L leaf r (.complete word) t W
  | entered (r:Frame) (input:ordinaryInput_ r) (hit:keep_ L r=true) (p:Begin)
      (source:r.file=p.source):NodeOp L leaf r (beginEvent p) 0 0

theorem node_operation (L:ℕ) (hL:0<L) (leaf:Routine):∃node:Routine,∃C e:ℕ,
    ∀{r evt t W},NodeOp L leaf r evt t W→let P:=C*(r.file.length+evt.code.length+1)^e
    ∃u≤P+t,node.takes r.file evt.code u (P+W):=by
  obtain ⟨direct,A,a,done_⟩:=directCall leaf
  obtain ⟨M,m,B,b,enter⟩:=Begin.action.computes
  let mesh:Routine:=⟨M,m⟩
  obtain ⟨selected,H,h,pick⟩:=marked direct mesh
  obtain ⟨Z,o,J,j,load⟩:=forward (selection L hL) selected.device selected.out
  have fee:PolyBound (fun n=>A*(n+1)^a+B*(n+1)^b+H*(n+1)^h+J*(n+1)^j+1):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,pays⟩:=fee
  refine ⟨⟨Z,o⟩,C,e,?_⟩;intro r evt t W act
  let n:=r.file.length+evt.code.length
  let P:=C*(n+1)^e
  have total:A*(n+1)^a+B*(n+1)^b+H*(n+1)^h+J*(n+1)^j+1≤P:=pays n
  have len:r.file.length≤n:=Nat.le_add_right ..
  have mono (K k:ℕ):K*(r.file.length+1)^k≤K*(n+1)^k:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right len 1) _)
  have hl:=mono H h;have jl:=mono J j;have bl:=mono B b
  have okay:ordinaryInput_ r:=by cases act with | ended h _ _ _ _ _=>exact h | entered h _ _ _=>exact h
  let R:Subtype ordinaryInput_:=⟨r,okay⟩
  have route:∃u≤A*(n+1)^a+B*(n+1)^b+t, (if keep_ L r then mesh else direct).takes r.file evt.code u (A*(n+1)^a+B*(n+1)^b+W):=by
    cases act with
    | ended input hit word t W exec=>
      obtain ⟨u,hu,ret⟩:=done_ ⟨r,word⟩ _ _ exec
      rw [hit,if_neg (by decide:false≠true)]
      have more:r.file.length+word.length≤r.file.length+(Event.complete word).code.length:=Nat.add_le_add_left (Nat.le_succ _) _
      have paid:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right more 1) a)
      have price:A*(r.file.length+word.length+1)^a≤A*(n+1)^a:=paid
      have both:A*(r.file.length+word.length+1)^a≤A*(n+1)^a+B*(n+1)^b:=price.trans (Nat.le_add_right ..)
      exact ⟨u,hu.trans (Nat.add_le_add_right both t),space_mono ret (Nat.add_le_add_right both W)⟩
    | entered input hit p eq=>
      obtain ⟨u,hu,out⟩:=enter p
      rw [hit,if_pos rfl]
      rw [←eq] at hu out
      exact ⟨u,by omega,space_mono out (by omega)⟩
  obtain ⟨u,hu,ran⟩:=route
  obtain ⟨v,hv,called⟩:=pick (keep_ L r) r.file evt.code u (A*(n+1)^a+B*(n+1)^b+W) ran
  obtain ⟨w,hw,final⟩:=load R (Fields.word evt.code) v _ called
  change w≤J*(r.file.length+1)^j+1+v at hw
  exact ⟨w,by change w≤P+t;omega,space_mono final (by change max (J*(r.file.length+1)^j) (H*(r.file.length+1)^h+(A*(n+1)^a+B*(n+1)^b+W))≤P+W;omega)⟩
end Paper7.NativeDfsExtension.Physical

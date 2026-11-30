import Paper7.NativeValueSpaceReturned
import Paper7.NormalBarrierTracePhysicalChoice

/-! The polynomial-space address machine has a uniform simulation by
a polynomial-time machine using only unary bounded-space triples.
The length of its answer need not be known in advance: padding is
computed after the actual physical answer, in the work-space machine.
The oracle machine can determine the padded width from its own input. -/
noncomputable section
namespace Paper7.NativeValueOracle.SpaceFile
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf WordSimulation.MultiTape CircuitLanguages
  CircuitLanguages.Preparation Relativized ReductionLanguages MainUniform Numbers NormalBarrier
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 700000

theorem joined {L R:Type} (s:L→Files.Word) (t:R→Files.Word) (v:L→Files.Word) (w:R→Files.Word)
    (left:Runs s v) (right:Runs t w):
    Runs (Sum.elim (fun l=>pair [false] (s l)) (fun r=>pair [true] (t r))) (Sum.elim v w):=by
  let src:L⊕R→Files.Word:=Sum.elim (fun l=>pair [false] (s l)) (fun r=>pair [true] (t r))
  let mark:L⊕R→Bool:=Sum.elim (fun _=>false) (fun _=>true)
  let tail_:L⊕R→Files.Word:=Sum.elim s t
  have eq:src=fun z=>pair [mark z] (tail_ z):=by funext z;cases z <;>rfl
  have tag:Prints src (fun z=>[mark z]):=eq ▸ (copy _).first
  obtain ⟨f,pf,go⟩:=trace (then_ (ordinary (copy (src∘Sum.inl)).second) left)
  obtain ⟨g,pg,post⟩:=trace (then_ (ordinary (copy (src∘Sum.inr)).second) right)
  let factor:L⊕R→ℕ:=Sum.elim f g
  have pos(z:L⊕R):0<factor z:=by cases z with | inl a=>exact pf a | inr b=>exact pg b
  apply from_trace (TraceClock.partition src (Sum.elim v w) mark factor pos tag Sum.inl Sum.inr go post ?_)
  intro z;cases z with
  | inl a=>exact Or.inl ⟨a,rfl,rfl⟩
  | inr b=>exact Or.inr ⟨b,rfl,rfl⟩

theorem triple {α:Type} {s v:α→Files.Word} (work:Runs s v):Relative BoundedSpace.language s v:=by
  obtain ⟨C,e,bound⟩:=size work
  let cap:=fun a=>C*((s a).length+1)^e
  have measured:N s cap:=mul (const s C) (BoundedSpace.constant_power e (plus (copy s).length_.computes (const s 1)))
  let saved:=fun a=>pair (v a) (s a)
  let filler:=fun a=>2*(cap a-(v a).length)
  let holes:=fun a=>List.replicate (filler a) false
  let padded:=fun a=>pair (v a) (holes a)
  have num:N saved filler:=mul (const saved 2) (minus ((copy saved).second.computes.then_ measured) (copy saved).first.length_.computes)
  have blank:Prints saved holes:=by
    apply ((Capped.totalize num).then_ (substitute _ (fun _=>[false]))).congr
    intro a;rw [←List.map_eq_flatMap];simp [holes,tally]
  have packed:Runs s padded:=around (copy s) work ((copy saved).first.both blank)
  have width:Prints s (fun a=>tally (padded a).length):=by
    apply (Capped.totalize (plus (mul (const s 2) measured) (const s 1))).congr
    intro a;apply congrArg tally
    simp only [padded,Product.pair_size,holes,List.length_replicate,filler]
    have lim:(v a).length≤cap a:=bound a;omega
  exact (BoundedSpace.known_width s padded packed width).after (copy padded).first.computes

end Paper7.NativeValueOracle.SpaceFile
#print axioms Paper7.NativeValueOracle.SpaceFile.joined
#print axioms Paper7.NativeValueOracle.SpaceFile.triple

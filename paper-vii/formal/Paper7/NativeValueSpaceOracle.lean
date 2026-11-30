import Paper7.NativeValueSpaceFiles

/-! The numeric oracle is the single decidable bounded-space language on
machine/input/unary-space triples. Each query names the actual decision
machine, not an arbitrary table claiming a bit result. -/
noncomputable section
namespace Paper7.NativeValueOracle.BoundedSpace
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf WordSimulation.MultiTape
open CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages
open MainUniform.Numbers
attribute [local irreducible] Prints Computes OneRound
set_option maxHeartbeats 750000

theorem constant_power {α:Type} {s:α→Files.Word} {v:α→ℕ} (d:ℕ) (h:N s v):N s (fun a=>(v a)^d):=by
  induction d with
  | zero=>simpa only [pow_zero] using const s 1
  | succ d ih=>simpa only [pow_succ] using mul ih h

theorem one_bit {α:Type} (s:α→Files.Word) (b:α→Bool) (h:SpaceFile.Runs s (fun a=>[b a])):
    OneRound language s (fun a=>[b a]):=by
  obtain ⟨D,o,A,e,machine⟩:=h
  let M:=call D o Decoder.Optional.bitMachine
  let W:=fun a=>A*((s a).length+1)^e
  let room:=fun a=>M.k*(2*(max (W a) 1)+1)
  let x:=fun a=>Fields.word (s a)
  let q:=fun a=>raw M (x a) (room a)
  have extent:N s (fun a=>(s a).length+1):=plus (copy s).length_.computes (const s 1)
  have measured:N s W:=mul (const s A) (constant_power e extent)
  have unit_or:N s (fun a=>max (W a) 1):=by
    let flag:=Capped.totalize (lt_ measured (const s 1))
    apply (MaskFile.choose flag (constant s (tally 1)) (Capped.totalize measured)).computes.congr
    intro a;by_cases le:W a<1
    · simp [le,max_eq_right le.le]
    · simp [le,max_eq_left (Nat.le_of_not_gt le)]
  have space:N s room:=mul (const s M.k) (plus (mul (const s 2) unit_or) (const s 1))
  have input:Prints s (Fields.bits∘x):=(copy s).congr (fun _=>(Fields.bits_word _).symm)
  have query:Prints s q:=written M s x room input (Capped.totalize space)
  unfold OneRound
  refine ⟨fun a=>[q a],(as_record query).computes.congr (fun _=>(List.append_nil _).symm),?_⟩
  intro a;obtain ⟨t,ret⟩:=machine a
  exact congrArg (fun z=>[z]) (bit_observed D o (x a) (b a) t (W a) ret)

theorem known_width {α:Type} (s v:α→Files.Word) (h:SpaceFile.Runs s v)
    (size_:Prints s (fun a=>tally (v a).length)):OneRound language s v:=by
  let n:=fun a=>(v a).length
  let src:=fun i:Σa,Fin (n a)=>Files.pair (s i.1) (tally i.2.val)
  let out:=fun i:Σa,Fin (n a)=>(v i.1)[i.2.val]
  let view:=fun i:Σa,Fin (n a)=>Files.pair (v i.1) (src i)
  have word_:Prints view (fun i=>List.ofFn (v i.1).get):=(copy view).first.congr (fun i=>(List.ofFn_get _).symm)
  have bit:=ProbeRow.bitAt view (n∘Sigma.fst) (fun i=>(v i.1).get) Sigma.snd word_ (copy view).second.second
  have actual:SpaceFile.Runs src (fun i=>[out i]):=
    SpaceFile.around (copy src).first (SpaceFile.reindex h Sigma.fst) bit
  apply (OneRound.many s n (fun a j=>[(v a)[j.val]]) size_ (one_bit src out actual)).congr
  intro a
  rw [←List.map_eq_flatMap]
  exact (List.ofFn_eq_map (f:=(v a).get)).symm.trans (List.ofFn_get _)
end Paper7.NativeValueOracle.BoundedSpace
#print axioms Paper7.NativeValueOracle.BoundedSpace.one_bit
#print axioms Paper7.NativeValueOracle.BoundedSpace.known_width

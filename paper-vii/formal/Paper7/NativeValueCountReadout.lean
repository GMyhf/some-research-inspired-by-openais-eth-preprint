import Paper7.NativeValueQueryLists

/-! Reading a residue from any counting function uses one true query per
requested bit. Zero width needs no queries. -/
noncomputable section
namespace Paper7.NativeValueOracle
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages

theorem count_word {α:Type} (s:α→Files.Word) (q:α→Input) (w:α→ℕ) (F:Input→ℕ)
    (bytes:Prints s (fun a=>Fields.bits (q a))) (wid:Prints s (fun a=>tally (w a))):
    OneRound (CountBits.oracle F) s (fun a=>NativeBinary.encode (w a) (F (q a):FinitePrecision.Word (w a))):=by
  let unit_:=fun (a:α) (i:Fin (w a))=>[(F (q a)).testBit i.val]
  let input:=fun z:Σa,Fin (w a)=>pair (s z.1) (tally z.2.val)
  have p:=copy input
  have addr:=tagged_address (p.first.then_ (bytes.reindex Sigma.fst)) p.second
  let ask:=fun z:Σa,Fin (w a)=>CountBits.address (q z.1) z.2.val
  have one:OneRound (CountBits.oracle F) input (fun z=>unit_ z.1 z.2):=by
    refine ⟨fun z=>[ask z],(as_record addr).computes.congr (fun z=>(List.append_nil _).symm),?_⟩
    intro z;exact congrArg (fun b=>[b]) (CountBits.answered F (q z.1) z.2.val)
  apply (OneRound.many s w unit_ wid one).congr;intro a
  rw [NativeBinary.encode_cast,NativeBinary.low_digits];change (List.finRange (w a)).flatMap (fun i=>[(F (q a)).testBit i.val])=_
  rw [←List.map_eq_flatMap];exact (List.ofFn_eq_map ..).symm

end Paper7.NativeValueOracle
#print axioms Paper7.NativeValueOracle.count_word

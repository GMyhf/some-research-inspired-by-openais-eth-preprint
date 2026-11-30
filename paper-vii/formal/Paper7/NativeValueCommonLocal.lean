import Paper7.NativeValueCommonCounts

/-! The ordinary root and the genuine O1 packet and inherited
lookups are branches of the same fixed O2 counter. A zero-width
witness for a bit contributes its actual value, including zero. -/
noncomputable section
namespace Paper7.NativeValueOracle.Common
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf CircuitLanguages CircuitLanguages.Preparation
  Relativized ReductionLanguages MainUniform Numbers CircuitEncoding.Code
attribute [local irreducible] Prints Computes OneRound
set_option maxHeartbeats 900000

theorem bit_count (b:Bool):Nat.card {_y:Fin 0→Bool//b=true}=if b then 1 else 0:=by
  cases b
  · simp
  · simp

theorem first_level {α:Type} (O:Input→ℕ) (s v:α→Files.Word) (op:OneRound (CountBits.oracle O) s v):
    Upper O ⟨α,s,v⟩:=by
  let n:=fun a=>(v a).length
  let ix:=(a:α)×Fin (n a)
  let src:=fun u:ix=>pair (s u.1) (tally u.2.val)
  let val:=fun u:ix=>(v u.1)[u.2.val]
  let P:Problem:=⟨ix,src,fun _=>0,fun p=>val p.1⟩
  let owner:=fun p:Padding.Var P.width=>p.1
  let raw:=P.witness
  have ask:OneRound (CountBits.oracle O) raw (fun p=>v p.1.1):=
    OneRound.before (copy raw).first.first.computes (op.reindex (fun p:Padding.Var P.width=>p.1.1))
  let ctx:=fun p:Padding.Var P.width=>pair (raw p) (v p.1.1)
  have bytes:Prints ctx (fun p=>List.ofFn (v p.1.1).get):=(copy ctx).second.congr (fun p=>(List.ofFn_get _).symm)
  have test:=ProbeRow.bitAt ctx (fun p=>n p.1.1) (fun p=>(v p.1.1).get) (fun p=>p.1.2) bytes (copy ctx).first.first.second
  refine ⟨P,⟨constant src [],⟨_,ask,test.computes⟩⟩,fun F c=>ofRound ?_⟩
  let qs:=fun u:ix=>CountBits.address (Fields.word (c.word u)) 0
  have addr:Prints src qs:=tagged_address (c.print.congr (fun i=>(Fields.bits_word _).symm)) (constant src [])
  have point:OneRound (CountBits.oracle F) src (fun i=>[val i]):=by
    unfold OneRound
    refine ⟨fun u=>[qs u],(as_record addr).computes.congr (fun _=>(List.append_nil _).symm),fun u=>?_⟩
    change [CountBits.oracle F (CountBits.address (Fields.word (c.word u)) 0)]=[val u]
    rw [CountBits.answered,c.correct]
    change [(Nat.card {_y:Fin 0→Bool//val u=true}).testBit 0]=[val u]
    rw [bit_count];cases val u <;>rfl
  apply (OneRound.many s n (fun a j=>[(v a)[j.val]]) op.measured point).congr
  intro a;rw [←List.map_eq_flatMap];exact (List.ofFn_eq_map (f:=(v a).get)).symm.trans (List.ofFn_get _)

theorem root (O:Input→ℕ) (std:CountCompiler.IsCount O):Upper O Addresses.root:=by
  let P:Problem:=⟨CNFPad.Job,CNFRoot.source,CNFPad.Job.n,CNFRoot.accepts⟩
  have spec:Checked O P:=⟨CNFRoot.width_,ofStage (Stage.ordinary O std CNFRoot.verifier.computes)⟩
  have actual (p:CNFPad.Job):P.count p=FixedDensity.num p.F:=by
    apply Nat.card_congr;exact Equiv.subtypeEquivRight (fun y=>CNFRoot.accepted ⟨p,y⟩)
  let w:=fun p:CNFPad.Job=>p.n+1;let n:=fun p:CNFPad.Job=>P.count p
  have fit (p:CNFPad.Job):n p<2^w p:=by
    have small:=Nat.card_le_card_of_injective (Subtype.val:{y:Fin p.n→Bool//CNFRoot.accepts ⟨p,y⟩=true}→_) Subtype.val_injective
    rw [Nat.card_fun,show Nat.card Bool=2 from by rw [Nat.card_eq_fintype_card,Fintype.card_bool],Nat.card_fin] at small
    change n p≤2^p.n at small;change n p<2^(p.n+1);rw [pow_succ];have:=Nat.two_pow_pos p.n;omega
  refine ⟨P,spec,fun F c=>?_⟩
  let lsb:=fun p:CNFPad.Job=>NativeBinary.encode (w p) ((n p:ℕ):FinitePrecision.Word (w p))
  have back:Prints lsb (fun p=>field (w p) (n p)):=by
    apply (CircuitBlocks.Boundary.Deployment.reverse_file.reindex lsb).congr;intro p
    simp only [Function.comp_apply,lsb,NativeBinary.encode_cast,PermissionExposedParameterField.field_reverse _ _ (fit p)]
  have ret:Post (CountBits.oracle F) P.src CNFRoot.output:=by
    apply ((ofRound (c.bits w CNFRoot.width_.successor)).after
      (back.then_ (SpaceCount.canonical w n (fun _=>Nat.zero_lt_succ _) fit)).computes).congr
    intro p;exact congrArg Fields.natField (actual p)
  exact reindex ret Subtype.val

end Paper7.NativeValueOracle.Common
#print axioms Paper7.NativeValueOracle.Common.first_level
#print axioms Paper7.NativeValueOracle.Common.root

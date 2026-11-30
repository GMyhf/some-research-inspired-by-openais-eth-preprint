import Paper7.CircuitOracleThinHeader
import Paper7.CircuitOracleThinPadding

/-! The machine presents one genuine canonical derived address,
including every payload and padding bit. The computed width is parsed
on tape, and the finite-control program has no access to its defining
mathematical function. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.ThinQuery
open CountBank Preparation SquareMachine

def body (h : Word) (k : ℕ) : Piece 13 :=
  (((Piece.arith (front h)).thenDo (.ofCode (scan some (fun _=>false)))).thenDo (.arith (pad k)))
def code (h : Word) (k : ℕ) : Piece 13 := (WidthReader.parser.thenDo measureInput).thenDo (body h k)
def charge (c k n v : ℕ) := WidthReader.price v (Fields.width v)+1+(2*n+1)+1+
  (fee c n+1+n+1+padFee n v k)

theorem prepared (h x : Word) (k v : ℕ) (A : Word→Bool) :
    ∃d : Data 13,Runs (code h k) (Fields.word (Tagged.pairWord (BinaryLength.digits v) x)) A Data.empty d
        (charge h.length k x.length v) ∧ d.word=(true::Relativized.header (h++x))++List.replicate ((x.length+2)^k+2^(4*v)) false := by
  let z:=BinaryLength.digits v
  let l:=Fields.unary z.length++z
  have media : Tagged.pairWord z x=l++x := by simp only [Tagged.pairWord,l,List.append_assoc]
  have len : l.length=2*z.length+1 := by simp [l,Fields.unary];omega
  have digits : z.length=Fields.width v := CircuitEncoding.Code.field_length ..
  have D:=WidthReader.computed v x A
  change Runs WidthReader.parser (Fields.word (Tagged.pairWord z x)) A Data.empty (WidthReader.data (2*z.length+1) v 0)
    (WidthReader.price v z.length) at D
  rw [media,←len,Suffix.decoded_boundary,digits] at D
  let src:=Fields.word (l++x)
  have measure:=run_join D (Suffix.counted l x A v)
  let bank_:=bank x.length v 0 (empty (prelude h x.length))
  have lead:=run_arith src A (l.length:ℤ) (prefix_done h x.length v)
  have text:=copied l x A bank_.reg (prelude h x.length)
  obtain ⟨t,le,s,paid,word⟩:=padding x.length v k (prelude h x.length++x)
  have tail:=run_more (run_arith src A ((l.length:ℤ)+x.length) paid) le
  have full:=run_join measure (run_join (run_join lead text) tail)
  refine ⟨_,media ▸ full,?_⟩
  exact word.trans (congrArg (fun m=>m++_) (header h x))

theorem query (w : ℕ→ℕ) (m : Payload.Program) (d : Option ℕ) (x : ReductionLanguages.Input) (A : Word→Bool) :
    let h:=SquareMachine.lead m d
    let v:=ThinInput.value w h.length x.1
    let M:=(code h m.2.2.2).ask
    ∃t≤charge h.length m.2.2.2 x.1 v+3,
      let C:=M.execute A 0 (M.initial (WidthMachine.media (ThinInput.value w h.length) x)) t
      M.command C=.halt ∧ M.readout C=A (derived (Payload.pad (Stage.Thin.growth w)) (Payload.request m d (sourceWord x)).word) := by
  let z:=(Payload.request m d (sourceWord x)).word
  let h:=SquareMachine.lead m d
  let v:=ThinInput.value w h.length x.1
  obtain ⟨p,path,bytes⟩:=prepared h (sourceWord x) m.2.2.2 v A
  obtain ⟨t,le,halt,asked⟩:=ask_run path
  have size : (sourceWord x).length=x.1 := List.length_ofFn ..
  have zl : z.length=x.1+h.length := by rw [show z=h++sourceWord x from payload_bits ..,List.length_append,size,Nat.add_comm]
  have work : Payload.work z=(x.1+2)^m.2.2.2 := by
    change Payload.work (Payload.request m d (sourceWord x)).word=_
    rw [Payload.work,Payload.loaded];simp only [Payload.request,Payload.clock,size]
  rw [size] at le bytes
  refine ⟨t,le,halt,asked.trans (congrArg A ?_)⟩
  rw [bytes,←show z=h++sourceWord x from payload_bits ..,derived,Payload.pad,work,zl]
  have reduce (a b j : ℕ) : a+b+j-a=b+j := by omega
  rw [reduce]
  rfl

end Paper7.CircuitLanguages.Relativized.Counter.ThinQuery
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ThinQuery.query

import Paper7.DNNFExplicitPinnedReader
import Paper7.FinitePrecisionUniversalBits
import Paper7.CircuitEncodingFields

/-! A field in the original indexed CNF codec is most-significant first.
The source enumerates the actual dyadic masks in decreasing order and
issues one read from the selected constant cell for every output bit. -/
namespace Paper7.DNNF.Explicit.PinnedFile
open BitStream WordSimulation WordSimulation.Bitonic WordSimulation.Bitonic.PublicTrace
open MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public

theorem scales (L:ℕ) (pos:0<L):dyads L=(List.range (addressWidth L)).map slots:=by
  have eq:L-1+1=L:=by omega
  simpa only [eq] using power_cut (L-1)
theorem field_digits (B x : ℕ) (h:x<2^B):CircuitEncoding.Code.field B x=
    ((List.range B).reverse.map (fun j=>x.testBit j)):=by
  apply List.ext_getElem
  · simp [CircuitEncoding.Code.field]
  · intro j small _
    simp [CircuitEncoding.Code.field,List.getElem_reverse,UniversalGenerator.digits_bit B x h]

theorem singletons (xs:List X) (f:X→Y):xs.flatMap (fun j=>[f j])=xs.map f:=by
  induction xs with | nil=>rfl | cons x r ih=>simp only [List.flatMap_cons,List.singleton_append,List.map_cons,ih]

theorem choose_keys (t:Test k) (yes no:ReadPlan k) (v:Fin k→ℕ) [Decidable (t.holds v)]:
    (ReadPlan.when_ t yes no).keys v=if t.holds v then yes.keys v else no.keys v:=by
  change (if t.scan.text v=[] then _ else _)=_
  by_cases even:t.holds v
  · rw [if_neg ((t.scanned v).mpr even),if_pos even]
  · rw [if_pos (by by_contra nz;exact even ((t.scanned v).mp nz)),if_neg even]

def bitCell (mask x z o:Term k):ReadPlan k:=ReadPlan.when_ (maskTest mask x) (.cell o) (.cell z)
def field (L x z o:Term k):ReadPlan k:=.dyadic true L (bitCell index x.up z.up o.up)
theorem field_keys (L x z o:Term k) (v:Fin k→ℕ) (room:x.eval v<L.eval v):
    (field L x z o).keys v=(CircuitEncoding.Code.field (addressWidth (L.eval v)) (x.eval v)).map
      (fun b=>if b then o.eval v else z.eval v):=by
  classical
  have pos:0<L.eval v:=by omega
  let B:=addressWidth (L.eval v)
  have fit:x.eval v<2^B:=room.trans_le (Nat.le_pow_clog (by decide) _)
  change ((dyads (L.eval v)).reverse).flatMap (fun j=>(bitCell index x.up z.up o.up).keys (extend v j))=_
  rw [scales _ pos,←List.map_reverse,List.flatMap_map,field_digits B _ fit,List.map_map]
  rw [←singletons ((List.range B).reverse)]
  apply List.flatMap_congr;intro j _
  rw [bitCell,choose_keys,mask_correct _ _ _ (index_value v (slots j)),Term.lifted]
  simp only [ReadPlan.cell,Term.lifted,Function.comp_apply]
  split <;>rfl

def widthField (L z o : Term k):ReadPlan k:=.append_ (.dyadic false L (.cell o.up)) (.cell z)
theorem width_keys (L z o:Term k) (v:Fin k→ℕ) (h:0<L.eval v):
    (widthField L z o).keys v=List.replicate (addressWidth (L.eval v)) (o.eval v)++[z.eval v]:=by
  change (dyads (L.eval v)).flatMap (fun i=>[o.up.eval (extend v i)])++[z.eval v]=_
  simp only [scales _ h,Term.lifted,List.flatMap_map]
  simp only [singletons,List.map_const',List.length_range]

end Paper7.DNNF.Explicit.PinnedFile
#print axioms Paper7.DNNF.Explicit.PinnedFile.field_keys

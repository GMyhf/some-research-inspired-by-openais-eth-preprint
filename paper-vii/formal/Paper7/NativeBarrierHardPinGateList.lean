import Paper7.NativeBarrierHardPinRAM
import Paper7.NativeBarrierHardPinSize
namespace Paper7.NativeHardPins.RAM
open CircuitEncoding DefinitionalCNF

def pinRows (ps:Pins w):CNF ℕ:=(List.finRange w).filterMap fun i=>(ps i).map fun b=>[(i.val,b)]
def numeric (w:ℕ) (ps:Pins w) (gs:List Gate) (out:ℕ):CNF ℕ:=pinRows ps++(printRows w gs++[[(out,true)]])
theorem pin_records (ps:Pins w) (g:ℕ):pinRows ps=rename address (units ps g):=by
  unfold pinRows rename units
  rw [List.map_filterMap];apply List.filterMap_congr;intro i _;cases ps i <;>rfl

theorem numeric_file (c:Circuit (Fin w)) (ps:Pins w):
    numeric w ps (code c.table) (address c.output)=rename address (formula c ps):=by
  rw [numeric,pin_records ps c.gates,printed_base]
  simp only [formula,CircuitEncoding.formula,cleaned,rename,List.map_append,List.map_cons,List.map_nil]

def decode (w g n:ℕ):Option (Wire (Fin w) g):=
  if l:n<w then some (.inl ⟨n,l⟩)
  else if h:n-w<g then some (.inr (⟨n-w,h⟩:Fin g).rev) else none

theorem back (v:Wire (Fin w) g):decode w g (address v)=some v:=by
  cases v with
  | inl i=>simp [decode,address,i.isLt]
  | inr i=>
    have h:¬w+i.rev.val<w:=by omega
    change (if l:w+i.rev.val<w then _ else if hp:w+i.rev.val-w<g then _ else none)=_
    simp only [dif_neg h,Nat.add_sub_cancel_left,dif_pos i.rev.isLt]
    apply congrArg some;apply congrArg Sum.inr
    have ee (lo:address (.inr i:Wire (Fin w) g)-w<g):(⟨address (.inr i:Wire (Fin w) g)-w,lo⟩:Fin g)=i.rev:=by apply Fin.ext;change w+i.rev.val-w=i.rev.val;omega
    rw [ee,Fin.rev_rev]

def parseFormula (w g:ℕ) (ps:Pins w) (gs:List Gate) (out:ℕ):CNF (Wire (Fin w) g):=
  (numeric w ps gs out).map fun C=>C.filterMap fun l=>(decode w g l.1).map fun v=>(v,l.2)

theorem parsed (c:Circuit (Fin w)) (ps:Pins w):parseFormula w c.gates ps (code c.table) (address c.output)=formula c ps:=by
  rw [parseFormula,numeric_file,rename,List.map_map]
  calc
    _=(formula c ps).map id:=by
      apply List.map_congr_left;intro C _
      induction C with|nil=>rfl|cons l ls ih=>simp [back,Function.comp_def] at *
    _=_:=List.map_id _

end Paper7.NativeHardPins.RAM
#print axioms Paper7.NativeHardPins.RAM.parsed


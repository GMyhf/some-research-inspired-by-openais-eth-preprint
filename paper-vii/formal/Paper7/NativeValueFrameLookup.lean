import Paper7.NativeValueAddressList

/-! Physical counting and random access in the actual self-delimiting
outer stack of independently addressed words. Counts and addresses are
printed by scanning its bytes rather than supplied as numerical advice. -/
noncomputable section
namespace Paper7.NativeValueOracle.FrameLookup
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf MainUniform Numbers CircuitLanguages
  CircuitLanguages.Preparation NormalBarrier.QuotientRecovery
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 900000

theorem length_:Prints FoldFiles.frames (fun xs=>tally xs.length):=by
  let ls:=id (α:=List Files.Word);let acc:=fun (_:List Files.Word) (j:ℕ)=>tally j
  have step:Computes (FoldFiles.ask ls acc) (FoldFiles.got ls acc):=(copy _).second.successor.computes
  have bound(xs:List Files.Word) (j:ℕ) (le:j≤(ls xs).length):(acc xs j).length≤1*((FoldFiles.base ls acc xs).length+1)^1:=by
    simp only [acc,tally,List.length_replicate,FoldFiles.base,Product.pair_size,one_mul,pow_one]
    have:=FoldFiles.length_ (ls xs);omega
  exact ((copy FoldFiles.frames).both (constant _ [])).then_ (Capped.totalize (FoldFiles.polynomial ls acc step 1 1 bound))

abbrev Lookup:=(xs:List Files.Word)×Fin xs.length
def source (p:Lookup):Files.Word:=pair (FoldFiles.frames p.1) (tally p.2.val)
def ls (p:Lookup):List Files.Word:=p.1
def value (p:Lookup):Files.Word:=p.1[p.2.val]
def held (p:Lookup) (j:ℕ):Files.Word:=if p.2.val<j then value p else []
def acc (p:Lookup) (j:ℕ):Files.Word:=pair (tally j) (pair (tally p.2.val) (held p j))

theorem update:Computes (FoldFiles.ask ls acc) (FoldFiles.got ls acc):=by
  let raw:=FoldFiles.ask ls acc;let body:=copy raw
  let old:=body.second
  let idx:=fun p:FoldFiles.Live ls=>p.2.val;let at_:=fun p:FoldFiles.Live ls=>p.1.2.val
  have same:=Capped.totalize (equals old.first.computes old.second.first.computes)
  have chosen:Prints raw (fun p:FoldFiles.Live ls=>held p.1 (idx p+1)):=by
    apply (MaskFile.choose same body.first old.second.second).congr
    intro p
    change (if decide (idx p=at_ p) then (ls p.1)[p.2.val] else held p.1 (idx p))=_
    by_cases eq:idx p=at_ p
    · rw [decide_eq_true eq,if_pos rfl,held,if_pos (show p.1.2.val < idx p+1 by change at_ p < idx p+1;omega)]
      exact getElem_congr_idx (c:=p.1.1) eq
    · rw [decide_eq_false eq,if_neg (by decide:false≠true)]
      have ok:p.1.2.val < idx p+1 ↔p.1.2.val < idx p:=by change at_ p < idx p+1 ↔at_ p < idx p;omega
      simp only [held,ok]
  exact (old.first.successor.both (old.second.first.both chosen)).computes

theorem item:Prints source value:=by
  have start:Prints source (FoldFiles.base ls acc):=by
    apply ((copy source).first.both ((constant source []).both ((copy source).second.both (constant source [])))).congr
    intro p;simp [FoldFiles.base,ls,acc,held,tally]
  have bound(p:Lookup) (j:ℕ) (le:j≤(ls p).length):(acc p j).length≤7*((FoldFiles.base ls acc p).length+1)^1:=by
    have cells: (value p).length≤(FoldFiles.frames p.1).length:=Addresses.cell_bound (List.getElem_mem p.2.isLt)
    have high: (held p j).length≤(FoldFiles.frames p.1).length:=by unfold held;split <;>first|exact cells|simp
    have n:=FoldFiles.length_ p.1;have pos:=p.2.isLt
    change j≤p.1.length at le
    simp only [FoldFiles.base,ls,acc,Product.pair_size,tally,List.length_replicate,pow_one];omega
  have computed:=start.then_ (Capped.totalize (FoldFiles.polynomial ls acc update 7 1 bound))
  apply computed.second.second.congr;intro p;exact if_pos p.2.isLt

end Paper7.NativeValueOracle.FrameLookup
#print axioms Paper7.NativeValueOracle.FrameLookup.length_
#print axioms Paper7.NativeValueOracle.FrameLookup.item

import Paper7.NativeValueChoiceBudgets

/-! An ordinary reader locates one of a variable number of variable
length reply blocks. Both its own length and the length of every
earlier block are measured on the public query before the oracle run. -/
noncomputable section
namespace Paper7.NativeValueOracle.ReplyBlocks
open NativeDfsControl NativeDfsControl.Files NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators
attribute [local irreducible] Prints Computes
variable {α:Type} (src:α→Files.Word) (N:α→ℕ) (bits:(a:α)→Fin (N a)→Files.Word)
abbrev Ix:=Σa,Fin (N a)
def item (v:Ix N):Files.Word:=pair (src v.1) (tally v.2.val)
def flat (a:α):Files.Word:=(List.finRange (N a)).flatMap (bits a)
def outer (a:α):Files.Word:=pair (src a) (flat N bits a)
def off (v:Ix N):ℕ:=∑j:Fin v.2.val,(bits v.1 (Fin.castLE v.2.isLt.le j)).length

theorem early {n:ℕ} (i:Fin n):(List.finRange n).take i.val=(List.finRange i.val).map (Fin.castLE i.isLt.le):=by
  apply List.ext_getElem
  · simp only [List.length_take,List.length_finRange,List.length_map,Nat.min_eq_left i.isLt.le]
  · intro j hj hk;apply Fin.ext
    simp only [List.getElem_take,List.getElem_map,List.getElem_finRange];rfl

theorem locate (v:Ix N):view (memory (flat N bits v.1)) (off N bits v) (bits v.1 v.2).length=bits v.1 v.2:=by
  obtain ⟨a,i⟩:=v;let L:=List.finRange (N a);let p:=(L.take i.val).flatMap (bits a)
  have loc:i.val<L.length:=by simpa only [L,List.length_finRange] using i.isLt
  have hit:L[i.val]=i:=Fin.ext (congrArg Fin.val (List.getElem_finRange loc))
  let tail:=(L.drop (i.val+1)).flatMap (bits a)
  have frame:L=(L.take i.val)++i::(L.drop (i.val+1)):=by
    have h:=List.take_append_drop i.val L;rw [List.drop_eq_getElem_cons loc,hit] at h;exact h.symm
  have words:flat N bits a=p++(bits a i++tail):=by
    change L.flatMap (bits a)=_;conv_lhs=>rw [frame];rw [List.flatMap_append,List.flatMap_cons]
  have len:p.length=off N bits ⟨a,i⟩:=by
    change ((List.finRange (N a)).take i.val |>.flatMap (bits a)).length=_
    rw [early,List.flatMap_map,List.length_flatMap,←List.ofFn_eq_map,List.sum_ofFn];rfl
  let m:=memory (flat N bits a)
  have w:view m 0 (p++(bits a i++tail)).length=p++(bits a i++tail):=by rw [←words];exact memory_view _
  have right:= (view_split m 0 p (bits a i++tail) w).2
  have mid:=(view_split m (0+p.length) (bits a i) tail right).1
  simpa only [Nat.zero_add,len] using mid

def request (v:Ix N):Files.Word:=pair (outer src N bits v.1) (tally v.2.val)
theorem source:Prints (request src N bits) (item src N):=(copy (request src N bits)).first.first.both (copy (request src N bits)).second

theorem start (sizes:Prints (item src N) (fun v=>(tally (bits v.1 v.2).length))):
    Prints (request src N bits) (fun v=>tally (off N bits v)):=by
  let s:=request src N bits;let n:=fun v:Ix N=>v.2.val
  let prior:=fun z:Σv:Ix N,Fin (n v)=>(⟨z.1.1,Fin.castLE z.1.2.isLt.le z.2⟩:Ix N)
  let q:=fun z:Σv:Ix N,Fin (n v)=>pair (s z.1) (tally z.2.val)
  have each:Prints q (fun z=>item src N (prior z)):=(copy q).first.first.first.both (copy q).second
  exact ChoiceGrid.sum_file (fun v (j:Fin (n v))=>(bits v.1 (Fin.castLE v.2.isLt.le j)).length)
    (copy s).second (each.then_ (sizes.reindex prior))

theorem chunk (sizes:Prints (item src N) (fun v=>tally (bits v.1 v.2).length)):
    Prints (request src N bits) (fun v=>bits v.1 v.2):=by
  let ns:=fun v:Ix N=>![off N bits v,(bits v.1 v.2).length]
  let s:=request src N bits
  have dims (j:Fin 2):Prints s (fun v=>tally (ns v j)):=by
    fin_cases j
    · exact start src N bits sizes
    · exact (source src N bits).then_ sizes
  have data:=frame s (by decide:2≤252) ns (fun v=>flat N bits v.1) dims (copy s).first.second
  obtain ⟨D,o,f,A,e,clk,written⟩:=PermissionExposedSliceFile.ordinary (.empty:Family 2) (by decide) (.var 0) (.var 1)
  exact data.raw clk (fun v=>(written (ns v) (flat N bits v.1)).trans (locate N bits v))

end Paper7.NativeValueOracle.ReplyBlocks
#print axioms Paper7.NativeValueOracle.ReplyBlocks.chunk

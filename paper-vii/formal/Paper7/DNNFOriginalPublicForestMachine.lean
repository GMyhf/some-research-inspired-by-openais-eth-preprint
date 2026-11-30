import Paper7.DNNFOriginalPublicForestBounds
import Paper7.DNNFOriginalPublicAllBagBits
import Paper7.WordMultiTapeCounterStreamRows

/-! One fixed ordinary machine discovers and sorts every bag in the
actual bare source geometry. Its single run reports all original
canonical bag coordinate lists and ends on a genuine absent transition. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call BagScan OrdinarySource
open DefinitionalCNF BitStream OrdinaryFile.Writer

def machine:=Fold.Replay.evaluator (controlBits measure) (controlBits generate) alphabet measure generate
def initial (xs : List Item) (mem : ℤ→Bool):=Fold.Replay.source (controlBits measure) (controlBits generate) 43 alphabet xs mem

theorem execute (s : Shape V) (sizes : List ℕ) (a w : ℕ) (mem : ℤ→Bool) :
    let ts:=Geometry.grammar s sizes
    let L:=(ts.map (part a)).sum
    let es:=entries a 0 s
    ∃v,v≤actualTime L a w ∧ let R:=run machine (initial (file a w ts) mem) v
       (∀z,R.tape 47 z 0=Interpreter.rows 0 mem (allRows L a w es) z) ∧ machine.table.get (MultiTape.code (read R))=none := by
  let ts:=Geometry.grammar s sizes
  let L:=(ts.map (part a)).sum
  let es:=entries a 0 s
  let B:=cap L a w
  let xs:=file a w ts
  let rs:=allRows L a w es
  have parts : extent a s+((tail sizes).map (part a)).sum=L:=by simp [L,ts,Geometry.grammar,tail,tree_fee]
  have lim : extent a s≤L:=by omega
  have nc : es.length≤L:=(bags_fit s 0 a).trans lim
  have max_ : after L a w es.length≤B:=by
    have h:=Nat.mul_le_mul_right (stepSize a w) nc
    dsimp [B,cap,after];omega
  have fields (e : Entry) (h : e∈es) : location e.first a e.count≤L:=by
    have inherent (tree : Shape V) (start : ℕ) (e : Entry) (h : e∈entries a start tree) :
        location e.first a e.count≤start+extent a tree:=by
      induction tree generalizing start with
      | bag vals=>
        obtain rfl:=List.mem_singleton.mp h
        simp [location,extent,Nat.add_assoc]
      | attach l r lh rh=>
        rcases List.mem_append.mp h with left|right
        · have v:=lh _ left;change _≤start+(2+extent a l+extent a r);omega
        · have v:=rh _ right;change _≤start+(2+extent a l+extent a r);omega
    exact (by simpa using inherent s 0 e h : location e.first a e.count≤extent a s).trans lim
  have range_:=Flat.extend_inside max_ (all_bounds L L a w le_rfl es fields)
  have charged:=Flat.line_fee rs B range_
  have cnt : rs.length≤L*factor a w:=by
    rw [show rs.length=(es.map Entry.count).sum*factor a w from full_count L a w es]
    exact Nat.mul_le_mul_right _ ((sum_names s 0 a).trans lim)
  have rowsFee:=charged.trans (Nat.mul_le_mul_right _ cnt)
  obtain ⟨h,hw,pass⟩:=second_pass s sizes a w
  let src:=first_pass a w ts
  obtain ⟨v,hv,mem_,stop⟩:=Fold.Replay.row_run (controlBits measure) (controlBits generate) alphabet measure generate
    (sufficient measure) (sufficient generate) xs mem rs src pass rfl
  have bytes : xs.length≤a+w+L:=byte_limit a w ts
  have estimate : (ts.map (fun z=>fee a z+1)).sum≤L*(7*a+6):=(measure_fee ts a).trans (Nat.mul_le_mul_right _ (token_bound ts a))
  have scan : cost a w ts≤2*a+2*w+L*(7*a+6):=Nat.add_le_add_left estimate _
  change h≤xs.length*budget B at hw
  have hp:=hw.trans (Nat.mul_le_mul_right (budget B) bytes)
  exact ⟨v,by unfold actualTime;change v≤2*a+2*w+L*(7*a+6)+(a+w+L)+(a+w+L)*budget B+8*(L*factor a w*(6*B+3))+19;omega,mem_,stop⟩

theorem original_banks {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) :
    let a:=addressWidth m
    let bits:=(sourceCodec (address m)).bits (s,F)
    let ts:=Geometry.grammar (erased s) (F.map List.length)
    let es:=entries a 0 (erased s)
    ∃u,u≤actualTime bits.length a w ∧ let R:=run machine (initial (file a w ts) (input bits)) u
      (∀path b,bagAt s path=some b→∃i,i<es.length ∧ ∀j : Fin w,∀p : Port a,
        R.tape 47 (spot (location (after bits.length a w i) a j.val) p) 0=
          bankPins (Equiv.refl (Fin m)) (Coordinates.listing (Equiv.refl _) b.toFinset).values (j,p)) ∧
      machine.table.get (MultiTape.code (read R))=none := by
  let a:=addressWidth m
  let bits:=(sourceCodec (address m)).bits (s,F)
  let ts:=Geometry.grammar (erased s) (F.map List.length)
  let es:=entries a 0 (erased s)
  have size : (ts.map (part a)).sum=bits.length:=by
    rw [source_length]
    change _=((sourceCodec (address m)).bits (s,F)).length
    rw [←actual_file]
    simp [view,a]
  obtain ⟨u,hu,run_,stop⟩:=execute (erased s) (F.map List.length) a w (input bits)
  change u≤actualTime ((ts.map (part a)).sum) a w at hu
  change ∀z,(run machine (initial (file a w ts) (input bits)) u).tape 47 z 0=Interpreter.rows 0 (input bits) (allRows ((ts.map (part a)).sum) a w es) z at run_
  rw [size] at hu run_
  refine ⟨u,hu,?_,stop⟩
  intro path b hit
  obtain ⟨i,hi,real⟩:=original_observation s F w path b hit
  exact ⟨i,hi,fun j p=>(run_ _).trans (real j p)⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan.original_banks

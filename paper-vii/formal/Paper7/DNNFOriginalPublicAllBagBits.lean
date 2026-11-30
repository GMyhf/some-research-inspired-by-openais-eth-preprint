import Paper7.DNNFOriginalPublicBagArena

/-! Read a canonical listing from any emitted bag bank, after all later
bags have finished. The earlier programs preserve every source bit and
all still-unallocated storage. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.Interpreter BagScan
open OrdinarySource DefinitionalCNF BitStream OrdinaryFile.Writer

theorem observe (mem : ℤ→Bool) (L a w : ℕ) (pre post : List Entry) (e : Entry)
    (originals : ∀v∈pre,location v.first a v.count≤L) (fields : location e.first a e.count≤L)
    (positive : 0<L) (mark : mem 0=true) (fresh : ∀i : ℕ,L ≤ i→mem i=false) :
    let slot:=after L a w pre.length
    ∀i : Fin w,∀p : Port a,rows 0 mem (allRows L a w (pre++e::post)) (spot (location slot a i.val) p)=
      (sortBlock a w e.count).run (raw mem e.first a e.count) (i,p) := by
  let slot:=after L a w pre.length
  let prior:=allRows L a w pre
  let old:=rows 0 mem prior
  let C:=location slot a w
  let T:=Hardware.arena slot a w
  have base : L≤slot:=Nat.le_add_right _ _
  have earlier : Flat.Inside slot prior:=all_bounds L L a w le_rfl pre originals
  have blank (i : Fin w) (p : Port a) : BagScan.word old (location slot a i.val) p=false:=by
    have h:slot≤spot (location slot a i.val) p:=(span slot a w i p).1
    exact (upper_unchanged mem slot prior earlier _ h).trans (fresh _ (base.trans h))
  have keep (j : ℕ) (hit : j<L) : old j=mem j:=stable mem L a w pre j hit
  have bits : raw old e.first a e.count=raw mem e.first a e.count:=by
    funext z;rcases z with ⟨i,j⟩
    have last:=Nat.mul_le_mul_right (a+1) (show i.val+1≤e.count from i.isLt)
    rw [Nat.succ_mul] at last
    apply keep
    dsimp [location] at fields ⊢
    have :=j.isLt;omega
  have sort_:=sorted old slot C T a w e.count e.first le_rfl (room ..) (fields.trans base) (positive.trans_le base) ((keep 0 positive).trans mark) blank
  rw [bits] at sort_
  dsimp only
  intro i p
  rw [series_rows,Flat.rows_append,allRows,Flat.rows_append]
  have bound : spot (location slot a i.val) p<next slot a w:=by
    have s:=(span slot a w i p).2
    have cap:=room slot a w
    rw [←ceiling_next]
    unfold ceiling;rw [Cell.Hardware.work_address];omega
  exact (stable _ (next slot a w) a w post _ bound).trans (sort_ i p)

theorem original_observation {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (path : List Bool)
    (b : List (Fin m)) (hit : bagAt s path=some b) :
    let a:=addressWidth m
    let src:=(sourceCodec (address m)).bits (s,F)
    let xs:=entries a 0 (erased s)
    ∃i,i<xs.length ∧ ∀j : Fin w,∀p : Port a,rows 0 (input src) (allRows src.length a w xs)
       (spot (location (after src.length a w i) a j.val) p)=
       bankPins (Equiv.refl (Fin m)) (Coordinates.listing (Equiv.refl _) b.toFinset).values (j,p) := by
  let a:=addressWidth m
  let src:=(sourceCodec (address m)).bits (s,F)
  let xs:=entries a 0 (erased s)
  let e:=Entry.mk (start a s path) b.length
  have yes : e∈xs:=by
    dsimp only [xs]
    rw [erased_entries,entries_eq]
    exact List.mem_map.mpr ⟨path,(members s path).mpr ⟨b,hit⟩,by simp [e,lengthAt,hit]⟩
  obtain ⟨pre,post,placed⟩:=List.append_of_mem yes
  obtain ⟨fields,bits⟩:=original s F path b hit
  obtain ⟨positive,mark⟩:=first_token s F
  have all_ (v : Entry) (h : v∈pre) : location v.first a v.count≤src.length:=by
    have live : v∈xs:=by rw [placed];exact List.mem_append_left _ h
    obtain ⟨p,vals,_,eq,data⟩:=located_entries s F v live
    rw [eq] at data ⊢
    exact data.1
  have h:=observe (input src) src.length a w pre post e all_ fields positive mark (past src)
  change raw (input src) e.first a e.count=rawPins (Equiv.refl (Fin m)) b.get at bits
  rw [bits,sparse_coordinates] at h
  refine ⟨pre.length,by change pre.length<xs.length;rw [placed];simp,?_⟩
  intro j p
  change rows 0 (input src) (allRows src.length a w xs) _=_
  rw [placed]
  exact h j p

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.original_observation

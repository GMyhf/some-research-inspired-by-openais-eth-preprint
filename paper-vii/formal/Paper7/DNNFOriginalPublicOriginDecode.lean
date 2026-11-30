import Paper7.DNNFOriginalPublicOriginEvents
import Paper7.DNNFOriginalPublicOriginHardware

/-! Decode the ordinal columns into the actual original bag operands.
Both kinds of original event and the final root bridge use values read
at their own time in the finite memory table. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins
open OrdinarySource BitRows WordSimulation OrdinaryFile.Writer

def name (s : State) : ℕ→Option ℕ | 0=>some s.next | h+1=>s.stack[h]?

theorem name_bit (s : State) (h j : ℕ):lane s h j=decide (name s h=some j):=by
  cases h <;> simp [lane,name]

theorem history_names (f : ℕ→Bool) (t : ℕ) :
    (history f t).next≤t ∧ ∀x∈(history f t).stack,x<(history f t).next:=by
  induction t with
  | zero=>exact ⟨le_refl _,by simp [history]⟩
  | succ t ih=>
    cases hit:f t with
    | false=>
      simp only [history,hit,advance,Bool.false_eq_true,if_false,List.mem_cons]
      refine ⟨Nat.succ_le_succ ih.1,?_⟩
      intro x h;rcases h with rfl|mem
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (ih.2 x mem)
    | true=>
      simp only [history,hit,advance,if_true]
      exact ⟨ih.1.trans (Nat.le_succ _),fun x h=>ih.2 x (List.tail_subset _ h)⟩

theorem bounded_name (f : ℕ→Bool) (t h j : ℕ) (n : name (history f t) h=some j):j≤t:=by
  obtain ⟨count_,all_⟩:=history_names f t
  cases h with
  | zero=>exact (Option.some.inj n) ▸ count_
  | succ h=>exact (all_ j (List.mem_of_getElem? n)).le.trans count_

def decode (m : ℤ→Bool) (b N t h : ℕ):=(List.range (N+1)).find? (fun j=>m (Memory.addr b N t h j))

theorem decoded (m : ℤ→Bool) (b N t h : ℕ) (f : ℕ→Bool) (ht : t≤N)
    (bits : ∀j<N+1,m (Memory.addr b N t h j)=lane (history f t) h j) :
    decode m b N t h=name (history f t) h:=by
  unfold decode
  cases result_:name (history f t) h with
  | none=>
    apply List.find?_range_eq_none.mpr
    intro j hj;rw [bits j hj,name_bit,result_];rfl
  | some k=>
    have hk : k<N+1:=Nat.lt_succ_of_le ((bounded_name _ _ _ _ result_).trans ht)
    apply List.find?_range_eq_some.mpr
    refine ⟨?_,List.mem_range.mpr hk,?_⟩
    · rw [bits _ hk,name_bit,result_];simp
    · intro j lower
      rw [bits _ (lower.trans hk),name_bit,result_]
      simp [Nat.ne_of_gt lower]

def chunk (w : ℕ) (b : Bool) (n r l : Option ℕ) : List (Row w):=
  if b then match r,l with | some x,some y=>bridge w x (some y)++[.join y] | _,_=>[]
  else n.elim [] (fun x=>[.leaf x])

theorem original_chunk (w : ℕ) (b : Bool) (s : State):
    chunk w b (name s 0) (name s 1) (name s 2)=(step w b s).1:=by
  obtain ⟨n,ss⟩:=s
  cases b with
  | false=>rfl
  | true=>cases ss with | nil=>rfl | cons u ss=>cases ss <;> rfl

def fromMemory (xs : List Bool) (w : ℕ) (m : ℤ→Bool) (base : ℕ) :=
  let N:=xs.length
  let at_:=decode m base N
  (List.ofFn (fun i : Fin N=>chunk w (xs.get i) (at_ i 0) (at_ i 1) (at_ i 2))).flatten++
    (at_ N 1).elim [] (fun c=>bridge w c none)

theorem complete (xs : List Bool) (w : ℕ) (m : ℤ→Bool) (base : ℕ) (nonempty : 0<xs.length)
    (bits : ∀t≤xs.length,∀h<xs.length+2,∀j<xs.length+1,m (Memory.addr base xs.length t h j)=lane (history (source xs) t) h j) :
    fromMemory xs w m base=generate w xs:=by
  have port (t : ℕ) (ht : t≤xs.length) (h : ℕ) (hh : h<xs.length+2) :=
    decoded m base xs.length t h (source xs) ht (bits t ht h hh)
  have cells (i : Fin xs.length):
      chunk w (xs.get i) (decode m base xs.length i 0) (decode m base xs.length i 1) (decode m base xs.length i 2)=
        (step w (xs.get i) (prior xs ⟨0,[]⟩ i.val)).1:=by
    rw [port _ i.isLt.le _ (by omega),port _ i.isLt.le _ (by omega),port _ i.isLt.le _ (by omega),original_chunk]
    rw [at_prefix _ _ i.isLt.le];rfl
  have final_:=port xs.length le_rfl 1 (by omega)
  have last_:history (source xs) xs.length=(scan w xs ⟨0,[]⟩).2:=by
    simpa only [List.take_length] using scanned_at w xs xs.length le_rfl
  rw [last_] at final_
  unfold fromMemory generate
  dsimp only
  rw [funext cells,final_]
  change (chunks w xs ⟨0,[]⟩).flatten++_=_
  rw [←as_chunks]
  congr 2
  change (scan w xs ⟨0,[]⟩).2.stack[0]?=(scan w xs ⟨0,[]⟩).2.stack.head?
  cases (scan w xs ⟨0,[]⟩).2.stack <;> rfl

theorem original_records (s : Shape V) (w : ℕ) (m : ℤ→Bool) (base : ℕ) (data : ℕ→SiteData I a w)
    (bits : ∀t≤(postorder s).length,∀h<(postorder s).length+2,∀j<(postorder s).length+1,
      m (Memory.addr base (postorder s).length t h j)=lane (history (source (postorder s)) t) h j):
    (fromMemory (postorder s) w m base).map (fields data)=flatRows (originalPlan s (fun i=>data (ordinal s 0 i))):=by
  have positive : 0<(postorder s).length:=by cases s <;> simp [postorder]
  rw [complete _ _ _ _ positive bits,recorded]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.original_records

import TrackedLocalCall
import Paper7.NativeDfsArchiveIndex
import Paper7.NativeDfsPolynomialFiles

/-! Fixed-order Pascal table input. Coefficients are little-endian in a
single N+1-bit width. The table is explicit prepared public data. -/
namespace SharpETH.Compact.PascalFrame
open Paper7 NativeDfsControl NativeDfsControl.Files NativeDfsControl.Parts
open NativeDfsControl.Archive
open NativePhysicalSlots.Stream NativeDfsLeaf NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public

def digit (N a c : Nat) : FinitePrecision.Word (N+1) := (a.choose c : Nat)
def key (N a c : Nat) : Fin (2*(N+1)) → Bool := fun i =>
  if h : i.val < N+1 then TrackedLocalCall.key N a ⟨i.val,h⟩
  else decide (i.val-(N+1) < c)

theorem key_word (N a c : Nat) :
    List.ofFn (key N a c) =
      List.ofFn (TrackedLocalCall.key N a) ++ List.ofFn (TrackedLocalCall.key N c) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi hj
    simp only [List.getElem_ofFn,key]
    by_cases h : i < N+1
    · rw [dif_pos h,List.getElem_append_left (by simpa only [List.length_ofFn] using h),
        List.getElem_ofFn]
    · rw [dif_neg h,List.getElem_append_right (by simpa only [List.length_ofFn] using Nat.le_of_not_gt h),
        List.getElem_ofFn]
      simp only [TrackedLocalCall.key,List.length_ofFn]

theorem key_inj (N a b c d : Nat) (ha : a≤N) (hb : b≤N) (hc : c≤N) (hd : d≤N) :
    key N a b = key N c d ↔ a=c ∧ b=d := by
  constructor
  · intro h
    have fst : TrackedLocalCall.key N a = TrackedLocalCall.key N c := by
      funext i
      have e := congrFun h (⟨i.val,by have := i.isLt; omega⟩ : Fin (2*(N+1)))
      have hi:=i.isLt
      simpa only [key,dif_pos hi,Fin.eta] using e
    have snd : TrackedLocalCall.key N b = TrackedLocalCall.key N d := by
      funext i
      have hi:=i.isLt
      have e := congrFun h (⟨N+1+i.val,by omega⟩ : Fin (2*(N+1)))
      have hn : ¬ N+1+i.val<N+1 := by omega
      simpa only [key,dif_neg hn,Nat.add_sub_cancel_left,TrackedLocalCall.key] using e
    exact ⟨(TrackedLocalCall.key_eq _ _ _ ha hc).mp fst,(TrackedLocalCall.key_eq _ _ _ hb hd).mp snd⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def menu (N : Nat) : List (Nat × Nat) :=
  (List.range (N+1)) ×ˢ (List.range (N+1))

def frames (N : Nat) : List (Frame (2*(N+1))) :=
  (menu N).map (fun q => (key N q.1 q.2, encode (N+1) (digit N q.1 q.2)))

def bank (N : Nat) : Files.Word := book (frames N)

theorem digit_val (N a c : Nat) (h : a≤N) :
    (digit N a c).val = a.choose c := by
  unfold digit
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  calc
    a.choose c ≤ 2^a := Nat.choose_le_two_pow a c
    _ ≤ 2^N := Nat.pow_le_pow_right (by decide) h
    _ < 2^(N+1) := by rw [pow_succ]; have p := Nat.two_pow_pos N; omega

private theorem read_unique (N : Nat) (a c : Nat) (ha : a≤N) (hc : c≤N)
    (xs : List (Nat × Nat)) (nodup : xs.Nodup)
    (valid : ∀ q∈xs, q.1≤N ∧ q.2≤N) :
    read_ (key N a c) (xs.map (fun q =>
      (key N q.1 q.2, encode (N+1) (digit N q.1 q.2)))) =
      if (a,c)∈xs then encode (N+1) (digit N a c) else [] := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    have vq := valid q (by simp)
    have e : key N a c = key N q.1 q.2 ↔ (a,c)=q := by
      rw [key_inj N a c q.1 q.2 ha hc vq.1 vq.2]
      cases q
      simp only [Prod.mk.injEq]
    change (if key N a c = key N q.1 q.2 then encode (N+1) (digit N q.1 q.2) else []) ++
      read_ (key N a c) _ = _
    rw [ih nodup.of_cons (fun k hk=>valid k (by simp [hk]))]
    by_cases h : (a,c)=q
    · subst q
      have absent : (a,c) ∉ qs := (List.nodup_cons.mp nodup).1
      simp [absent]
    · rw [if_neg (fun u=>h (e.mp u))]
      simp [h]

theorem read_cell (N a c : Nat) (ha : a≤N) (hc : c≤N) :
    read_ (key N a c) (frames N) = encode (N+1) (digit N a c) := by
  unfold frames
  have dup : (menu N).Nodup := List.nodup_range.product List.nodup_range
  rw [read_unique N a c ha hc _ dup]
  · exact if_pos (by rw [menu,List.mem_product]; exact ⟨List.mem_range.mpr (by omega),List.mem_range.mpr (by omega)⟩)
  · intro q h
    rcases q with ⟨j,k⟩
    have m := List.mem_product.mp h
    exact ⟨by have := List.mem_range.mp m.1; omega,by have := List.mem_range.mp m.2; omega⟩

theorem bank_extent (N : Nat) :
    (bank N).length = (N+1)*(N+1)*((N+1)*(2*(N+1)+1)) := by
  have all (xs : List (Nat×Nat)) :
      (book (xs.map (fun q => (key N q.1 q.2, encode (N+1) (digit N q.1 q.2))))).length =
        xs.length*((N+1)*(2*(N+1)+1)) := by
    induction xs with
    | nil => simp [book]
    | cons x xs ih =>
      simp only [book,List.map_cons,List.flatMap_cons,List.length_append,List.length_cons]
      change (stamp (List.ofFn (key N x.1 x.2)) (encode (N+1) (digit N x.1 x.2))).length +
        (book (xs.map _)).length = _
      rw [row_cost,List.length_ofFn,encode_length,ih]
      ring
  rw [bank,frames,all]
  unfold menu
  rw [List.length_product,List.length_range]

theorem cut {J : Type} {src : J→Files.Word} {N y : J→Nat}
    (sz : Prints src (fun j=>tally (N j+1))) (y_ : Prints src (fun j=>tally (y j)))
    (bound : ∀j,y j≤N j) : Prints src (fun j=>List.ofFn (TrackedLocalCall.key (N j) (y j))) := by
  let nums : J→Fin 2→Nat := fun x=>![N x+1,y x]
  have args (i : Fin 2) : Prints src (fun j=>tally (nums j i)) := by
    fin_cases i
    · exact sz
    · exact y_
  have gap : Prints src (fun j=>tally (N j+1-y j)) :=
    term src (by decide : 2≤252) nums args ((Term.var 0).minus (.var 1))
  have falseBits := gap.then_ (substitute (fun j=>tally (N j+1-y j)) (fun _=>[false]))
  apply (y_.append falseBits).congr
  intro j
  rw [TrackedLocalCall.key_bytes _ _ (bound j), ←List.map_eq_flatMap,List.map_const']
  simp only [tally,List.length_replicate]

theorem physical_lookup {J : Type} {src : J→Files.Word} {N a c : J→Nat}
    (sz : Prints src (fun j=>tally (N j+1))) (a_ : Prints src (fun j=>tally (a j)))
    (c_ : Prints src (fun j=>tally (c j))) (bank_ : Prints src (fun j=>bank (N j)))
    (ha : ∀j,a j≤N j) (hc : ∀j,c j≤N j) :
    Prints src (fun j=>encode (N j+1) (digit (N j) (a j) (c j))) := by
  let keys := fun j=>key (N j) (a j) (c j)
  have code : Prints src (fun j=>List.ofFn (keys j)) :=
    ((cut sz a_ ha).append (cut sz c_ hc)).congr (fun j=>(key_word ..).symm)
  exact ((code.both bank_).then_
    (read_book (fun j=>2*(N j+1)) keys (fun j=>frames (N j)))).congr
      (fun j=>read_cell _ _ _ (ha j) (hc j))

#print axioms physical_lookup
#print axioms read_cell
#print axioms bank_extent
#print axioms key_word
#print axioms key_inj
#print axioms digit_val
end SharpETH.Compact.PascalFrame

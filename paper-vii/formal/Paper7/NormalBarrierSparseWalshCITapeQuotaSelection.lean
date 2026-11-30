import Paper7.NormalBarrierSparseWalshCITapeQuotaRun

/-! A sorted block is truncated at the numerical binary cap. When
the next seed starts, the retained length is independent of every
earlier seed and no counter can wrap back into the accepted range. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Quota
open NativeDfsControl.Files
def counter (s:State) (k:Word) (w:ℕ):=if s.key=k then s.n.val%2^w else 0
def block (k:Word) (w:ℕ) (c:Fin (2^w)) (xs:List Word):=xs.map (fun p=>(⟨k,w,c,p⟩:Row))
def fold (s:State) (rs:List Row):=rs.foldl next_ s
theorem append (s:State) (a b:List Row):chosen s (a++b)=chosen s a++chosen (fold s a) b := by
  induction a generalizing s with
  | nil=>rfl
  | cons r rs ih=>simp only [List.cons_append,chosen,ih,List.append_assoc];rfl
theorem next_value (s:State) (k:Word) (w:ℕ) (c:Fin (2^w)) (v:Word):
    counter (next_ s ⟨k,w,c,v⟩) k w=if counter s k w<c.val then counter s k w+1 else counter s k w := by
  change (if k=k then amount s ⟨k,w,c,v⟩%2^w else 0)=_
  rw [if_pos rfl,Nat.mod_eq_of_lt (small s ⟨k,w,c,v⟩)];rfl
theorem take (s:State) (k:Word) (w:ℕ) (c:Fin (2^w)) (xs:List Word):
    chosen s (block k w c xs)=xs.take (c.val-counter s k w) := by
  induction xs generalizing s with
  | nil=>simp [block,chosen]
  | cons a as ih=>
    change (if decide (counter s k w<c.val) then [a] else [])++chosen (next_ s ⟨k,w,c,a⟩) (block k w c as)=_
    rw [ih,next_value];by_cases h:counter s k w<c.val
    · rw [if_pos h,show c.val-counter s k w=(c.val-(counter s k w+1))+1 by omega]
      simp [h]
    · rw [if_neg h,show c.val-counter s k w=0 by omega];simp [h]
theorem final_key (s:State) (k:Word) (w:ℕ) (c:Fin (2^w)) (xs:List Word) (nonempty:xs≠[]):
    (fold s (block k w c xs)).key=k := by
  induction xs generalizing s with
  | nil=>contradiction
  | cons a xs ih=>cases xs with
    | nil=>rfl
    | cons b bs=>exact ih (next_ s ⟨k,w,c,a⟩) (List.cons_ne_nil _ _)
structure Group where
  key:Word
  w:ℕ
  c:Fin (2^w)
  contents:List Word
def Group.rows (g:Group):=block g.key g.w g.c g.contents
def Group.selected (g:Group):=g.contents.take g.c.val
theorem distinct_groups (s:State) (gs:List Group) (unique:(gs.map Group.key).Nodup)
    (first:∀g∈gs,counter s g.key g.w=0):
    chosen s (gs.flatMap Group.rows)=gs.flatMap Group.selected := by
  induction gs generalizing s with
  | nil=>rfl
  | cons g gs ih=>
    have fresh:=List.nodup_cons.mp unique
    simp only [List.flatMap_cons,append,Group.rows,take,first g List.mem_cons_self,Nat.sub_zero,Group.selected]
    apply congrArg (List.append _)
    apply ih _ fresh.2
    intro h mh
    by_cases empty:g.contents=[]
    · have same:fold s (block g.key g.w g.c g.contents)=s:=by rw [empty];rfl
      rw [same];exact first h (List.mem_cons_of_mem _ mh)
    · have k:=final_key s g.key g.w g.c g.contents empty
      have diff:g.key≠h.key:=fun e=>fresh.1 (e ▸ List.mem_map_of_mem mh)
      simp [counter,k,diff]
theorem started (gs:List Group) (unique:(gs.map Group.key).Nodup):
    chosen initial (gs.flatMap Group.rows)=gs.flatMap Group.selected:=distinct_groups initial gs unique (by intro g _;simp [counter,initial])

end Paper7.NormalBarrier.SparseWalshCI.Quota
#print axioms Paper7.NormalBarrier.SparseWalshCI.Quota.started


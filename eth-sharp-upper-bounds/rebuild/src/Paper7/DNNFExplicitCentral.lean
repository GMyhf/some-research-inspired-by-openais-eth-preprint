import Paper7.DNNFExplicitTail

/-! Strict central representatives and their outward children never
wrap modulo N. The joint two-child injection is therefore valid on the
actual finite nonzero central frequency set. -/
namespace Paper7.DNNF.Explicit
variable {N : ℕ} [NeZero N]

def reduce (z : Point) : Square N := (z.1,z.2)
def representative (k : Square N) : Point := (k.1.valMinAbs,k.2.valMinAbs)

omit [NeZero N] in
theorem reduce_representative (k : Square N) : reduce (representative k)=k := by
  apply Prod.ext <;> simp [reduce,representative]

omit [NeZero N] in
theorem representative_injective : Function.Injective (representative : Square N→Point) :=
  Function.LeftInverse.injective reduce_representative

omit [NeZero N] in
theorem representative_nonzero {k : Square N} (nonzero : k≠(0,0)) : representative k≠(0,0) := by
  intro h
  have eq:=congrArg (reduce (N:=N)) h
  rw [reduce_representative] at eq
  exact nonzero (by simpa [reduce] using eq)

def box (N : ℕ) (p : ℤ) (z : Point) : Prop := p*|z.1|<(N:ℤ) ∧ p*|z.2|<(N:ℤ)

omit [NeZero N] in
theorem rotate_box (j : Fin 4) (p : ℤ) (z : Point) : box N p (rotate j z)↔box N p z := by
  fin_cases j <;> simp [box,rotate,abs_neg,and_comm]

omit [NeZero N] in
theorem unrotate_box (j : Fin 4) (p : ℤ) (z : Point) : box N p (unrotate j z)↔box N p z := by
  fin_cases j <;> simp [box,unrotate,abs_neg,and_comm]

omit [NeZero N] in
theorem shear_box (b : Bool) (z : Point) (small : box N 4 z) : box N 2 (shear b z) := by
  have hx:=small.1
  have hy:=small.2
  have sum:2*|z.1+z.2|<(N:ℤ):=by have h:=abs_add_le z.1 z.2;omega
  have left:2*|z.1|<(N:ℤ):=by have h:=abs_nonneg z.1;omega
  have right:2*|z.2|<(N:ℤ):=by have h:=abs_nonneg z.2;omega
  cases b
  · exact ⟨left,sum⟩
  · exact ⟨sum,right⟩

omit [NeZero N] in
theorem outward_box (j : Fin 4) (b : Bool) (z : Point) (small : box N 4 z) :
    box N 2 (outward j b z) :=
  (rotate_box j 2 _).mpr (shear_box b _ ((unrotate_box j 4 _).mpr small))

theorem representative_reduce (z : Point) (small : box N 2 z) :
    representative (reduce (N:=N) z)=z := by
  have one (u : ℤ) (hu : 2*|u|<(N:ℤ)) : (u : ZMod N).valMinAbs=u:=by
    apply (ZMod.valMinAbs_spec _ _).mpr
    refine ⟨rfl,?_,?_⟩
    · have lo:=neg_abs_le u;omega
    · have hi:=le_abs_self u;omega
  exact Prod.ext (one z.1 small.1) (one z.2 small.2)

omit [NeZero N] in
theorem reduce_outward (j : Fin 4) (b : Bool) (z : Point) :
    reduce (N:=N) (outward j b z)=outwardM j b (reduce z) := by
  fin_cases j <;> cases b <;>
    simp [reduce,outward,rotate,unrotate,shear,outwardM,rotateM,unrotateM,shearM]

theorem oriented_injective {z t : Point} (nz : z≠(0,0)) (nt : t≠(0,0)) (b d : Bool)
    (eq : outward (sector z) b z=outward (sector t) d t) : z=t ∧ b=d := by
  obtain ⟨a,rfl⟩:=place_surjective z nz
  obtain ⟨c,rfl⟩:=place_surjective t nt
  rw [sector_place,sector_place,←child_position,←child_position] at eq
  have same : (a,b)=(c,d):=child_injective (place_injective eq)
  exact ⟨congrArg place (congrArg Prod.fst same),congrArg Prod.snd same⟩

def frequencyChild (k : Square N) (b : Bool) : Square N := outwardM (sector (representative k)) b k

theorem child_representative {k : Square N} (small : centered k) (b : Bool) :
    representative (frequencyChild k b)=outward (sector (representative k)) b (representative k) := by
  have eq:=reduce_outward (N:=N) (sector (representative k)) b (representative k)
  rw [reduce_representative] at eq
  rw [frequencyChild,←eq]
  exact representative_reduce _ (outward_box _ _ _ small)

theorem frequencyChild_injective {k l : Square N} (ksmall : centered k) (lsmall : centered l)
    (knonzero : k≠(0,0)) (lnonzero : l≠(0,0)) (b d : Bool)
    (eq : frequencyChild k b=frequencyChild l d) : k=l ∧ b=d := by
  have same:=congrArg representative eq
  rw [child_representative ksmall,child_representative lsmall] at same
  have injective:=oriented_injective (representative_nonzero knonzero) (representative_nonzero lnonzero) b d same
  exact ⟨representative_injective injective.1,injective.2⟩

def centerSet (N : ℕ) [NeZero N] : Finset (Square N) :=
  Finset.univ.filter (fun k=>centered k ∧ k≠(0,0))

theorem central_injection : Set.InjOn (fun p : Square N×Bool=>frequencyChild p.1 p.2)
    (↑((centerSet N).product (Finset.univ : Finset Bool)) : Set (Square N×Bool)) := by
  intro a ha b hb eq
  have am:= (Finset.mem_filter.mp (Finset.mem_product.mp ha).1).2
  have bm:= (Finset.mem_filter.mp (Finset.mem_product.mp hb).1).2
  have same:=frequencyChild_injective am.1 bm.1 am.2 bm.2 a.2 b.2 eq
  exact Prod.ext same.1 same.2

#print axioms child_representative
#print axioms central_injection
end Paper7.DNNF.Explicit

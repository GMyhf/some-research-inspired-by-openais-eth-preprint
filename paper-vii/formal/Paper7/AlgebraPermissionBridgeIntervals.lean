import Paper7.AlgebraPermissionBridgeCoverage

/-! For disjoint consecutive switch intervals of width at most six,
contract every interval to the position of its first vertex. Every other
vertex is a singleton. The resulting labels are monotone and their fibers
have size at most six, independently of the settings of all switches. -/
namespace Paper7.PermissionBridgeIntervals
open Finset PermissionBridgeReach PermissionBridgeLayout
open scoped Classical

variable {V B:Type} [Fintype V] {m:ℕ} (port:B×Fin (m+1)↪V) (time:V→ℕ) (inj:Function.Injective time)
  (consecutive:∀b (j:Fin (m+1)),time (port (b,j))=time (port (b,0))+j.val)

noncomputable def level(x:V):ℕ:=if wit:∃t,port t=x then time (port (wit.choose.1,0)) else time x

omit [Fintype V] in
theorem on (b:B)(j:Fin (m+1)):level port time (port (b,j))=time (port (b,0)):=by
  have h:∃t,port t=port (b,j):=⟨_,rfl⟩
  rw [level,dif_pos h,port.injective h.choose_spec]

include consecutive in
omit [Fintype V] in
theorem lower (x:V):level port time x≤time x:=by
  by_cases h:∃t,port t=x
  · obtain ⟨⟨b,j⟩,rfl⟩:=h
    rw [on,consecutive b j];omega
  · exact (dif_neg h).le

include inj consecutive in
omit [Fintype V] in
theorem range (x y:V) (lo:level port time y≤time x)(hi:time x≤time y):level port time x=level port time y:=by
  by_cases h:∃t,port t=y
  · obtain ⟨⟨b,j⟩,rfl⟩:=h
    rw [on] at lo ⊢
    rw [consecutive b j] at hi
    let i:Fin (m+1):=⟨time x-time (port (b,0)),by have hj:=j.isLt;omega⟩
    have same:port (b,i)=x:=inj (by rw [consecutive];dsimp only [i];omega)
    exact same ▸ on port time b i
  · have yy:level port time y=time y:=dif_neg h
    rw [yy] at lo
    exact congrArg (level port time) (inj (Nat.le_antisymm hi lo))

include inj consecutive in
omit [Fintype V] in
theorem monotone {x y:V}(h:time x≤time y):level port time x≤level port time y:=by
  by_cases l:time x≤level port time y
  · exact (lower port time consecutive x).trans l
  · exact (range port time inj consecutive x y (by omega) h).le

include inj in
theorem small (width:m+1≤6) (j:ℕ):Small (level port time) j:=by
  classical
  let T:=univ.filter (fun v=>level port time v=j)
  by_cases hit:∃b,time (port (b,0))=j
  · obtain ⟨b,start⟩:=hit
    let f:Fin (m+1)↪V:=⟨fun i=>port (b,i),fun _ _ e=>congrArg Prod.snd (port.injective e)⟩
    have sub:T⊆univ.map f:=by
      intro x hx
      have t:level port time x=j:=(mem_filter.mp hx).2
      by_cases old:∃p,port p=x
      · obtain ⟨⟨c,i⟩,rfl⟩:=old
        rw [on] at t
        have cb:c=b:=congrArg Prod.fst (port.injective (inj (t.trans start.symm)))
        exact mem_map.mpr ⟨i,mem_univ _,by subst c;rfl⟩
      · have eq:time x=j:=(show level port time x=time x from dif_neg old).symm.trans t
        exact mem_map.mpr ⟨0,mem_univ _,inj (start.trans eq.symm)⟩
    have bound:=card_le_card sub
    simpa only [card_map,card_univ,Fintype.card_fin] using bound.trans (by simpa using width : (univ.map f).card≤6)
  · have all(x:V)(hx:x∈T):time x=j:=by
      have t:level port time x=j:=(mem_filter.mp hx).2
      by_cases old:∃p,port p=x
      · obtain ⟨⟨b,i⟩,rfl⟩:=old;exact (hit ⟨b,(on port time b i).symm.trans t⟩).elim
      · exact (show level port time x=time x from dif_neg old).symm.trans t
    have single:T.card≤1:=card_le_one.mpr (fun x hx y hy=>inj ((all x hx).trans (all y hy).symm))
    exact single.trans (by decide)

variable [LinearOrder V] (G:Graph V)

include inj consecutive in
omit [LinearOrder V] in
theorem shape (width:m+1≤6) (step:∀x y,G x y=true→(∃b i j,x=port (b,i) ∧ y=port (b,j)) ∨ time y=time x+1):
    Shape G (level port time):=by
  have forward(x y:V)(lt_:level port time x<level port time y)(arc:shadow G x y=true):time y=time x+1:=by
    rcases (show G x y=true ∨ G y x=true from by simpa [shadow] using arc) with direct|back
    · rcases step x y direct with ⟨b,i,j,rfl,rfl⟩|clock
      · rw [on,on] at lt_;omega
      · exact clock
    · rcases step y x back with ⟨b,i,j,rfl,rfl⟩|clock
      · rw [on,on] at lt_;omega
      · have bad:=monotone port time inj consecutive (show time y≤time x by omega);omega
  refine ⟨?_,fun j=>Or.inl (small port time inj width j)⟩
  intro t x y z w l h q r a b
  have xy:=forward x y (by omega) a;have zw:=forward z w (by omega) b
  have eq:time x=time z:=by
    rcases lt_trichotomy (time x) (time z) with lt_|eq|gt
    · have cross:=monotone port time inj consecutive (show time y≤time z by omega);omega
    · exact eq
    · have cross:=monotone port time inj consecutive (show time w≤time x by omega);omega
  exact ⟨inj eq,inj (by omega)⟩

#print axioms monotone
#print axioms small
#print axioms shape
end Paper7.PermissionBridgeIntervals

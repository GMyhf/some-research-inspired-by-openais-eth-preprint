import Paper7.DegreeThreePlaneAnchor

/-! A corridor may have no intervening column.  Equality is retained only
between seam pins; the actual terminal edges turn every assembled corridor
into a nonempty directed walk with only temporary internal sites. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths
open Mesh
variable {n m:ℕ} {T:ExactTable n m}

def Link (T:ExactTable n m) (a b:Address T):Prop:=a=b ∨ Follow T a b

theorem Link.refl (a:Address T):Link T a a:=Or.inl rfl

theorem Link.append {a b c:Address T} (h:Link T a b) (temp:b.temporary)
    (z:Link T b c):Link T a c:=by
  rcases h with rfl|h
  · exact z
  rcases z with rfl|z
  · exact Or.inr h
  exact Or.inr (h.append temp z)

theorem Link.after {a b c:Address T} (edge:Step T a b) (temp:b.temporary)
    (h:Link T b c):Follow T a c:=by
  rcases h with rfl|h
  · exact .one edge
  exact .via edge temp h

theorem Link.before {a b c:Address T} (h:Link T a b) (temp:b.temporary)
    (edge:Step T b c):Follow T a c:=by
  rcases h with rfl|h
  · exact .one edge
  exact h.append temp (.one edge)

def Along (T:ExactTable n m) (r:Fin 4) (a b:Address T):Prop:=
  Link T (dir r a b).1 (dir r a b).2

theorem Along.refl (r:Fin 4) (a:Address T):Along T r a a:=by
  unfold Along dir;split <;>exact Link.refl a

theorem Along.append {r:Fin 4} {a b c:Address T} (h:Along T r a b)
    (temp:b.temporary) (z:Along T r b c):Along T r a c:=by
  by_cases even:r.val%2=0 <;>simp only [Along,dir,even,if_true,if_false] at *
  · exact z.append temp h
  · exact h.append temp z

theorem span (a len:ℕ) (bound:a+len≤K T+1) (row:Fin (3*m)) (r:Fin 4)
    (free:∀(j:ℕ) (_low:a≤j) (high:j<a+len),
      disjointRow T ⟨j,by omega⟩ row):
    Along T r (.pin ⟨a,by omega⟩ row r) (.pin ⟨a+len,by omega⟩ row r):=by
  induction len with
  | zero=>exact Along.refl r _
  | succ len ih=>
    have previous:a+len≤K T+1:=by omega
    have middle:=ih previous (fun j low high=>free j low (by omega))
    let c:Fin (K T+1):=⟨a+len,by omega⟩
    have edge:Along T r (.pin c.castSucc row r) (.pin c.succ row r):=
      Or.inr (.one (Step.straight c row r (free c.val (by dsimp [c];omega) (by dsimp [c];omega))))
    exact middle.append (by trivial) edge

theorem pin_span (a b:Fin (K T+2)) (ordered:a.val≤b.val) (row:Fin (3*m)) (r:Fin 4)
    (free:∀c:Fin (K T+1),a.val≤c.val→c.val<b.val→disjointRow T c row):
    Along T r (.pin a row r) (.pin b row r):=by
  have eq_:a.val+(b.val-a.val)=b.val:=Nat.add_sub_of_le ordered
  have h:=span a.val (b.val-a.val) (T:=T) (by have:=b.isLt;omega) row r
    (fun j low high=>by
      apply free ⟨j,by have:=b.isLt;omega⟩
      · exact low
      · change j<b.val;omega)
  simpa only [eq_] using h

theorem joined (r:Fin 4) {a u v b:Address T}
    (left:Step T (dir r a u).1 (dir r a u).2) (ut:u.temporary)
    (middle:Along T r u v) (vt:v.temporary)
    (right:Step T (dir r v b).1 (dir r v b).2):
    Follow T (dir r a b).1 (dir r a b).2:=by
  by_cases even:r.val%2=0 <;>simp only [Along,dir,even,if_true,if_false] at *
  · exact .via right vt (middle.before ut left)
  · exact .via left ut (middle.before vt right)

end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths.pin_span
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths.joined

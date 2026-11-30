import Paper7.AlgebraPlacementBipartite
import Paper7.AlgebraGridInputSize

/-! Native P5 creation tables at an actual degree-four vertex of the
nearest-neighbor grid. The other vertices retain their true boundary
degrees. -/

namespace Paper7.Placement.Square

open CanonicalLift Filtered

abbrev V (n : ℕ) := Grid.Vertex (n+2)
abbrev Edge (n : ℕ) := Grid.Edge (n+2)
abbrev Wire (n h : ℕ) := Edge n×Fin h
abbrev Port (n h : ℕ) (v : V n) := Grid.Incident (n+2) v×Fin h

def center (n : ℕ) : V n := (⟨1,by omega⟩,⟨1,by omega⟩)

def direction {n : ℕ} (e : Edge n) : Bool := match e with | .inl _ => false | .inr _ => true

private theorem same_edge {n : ℕ} (e f : Edge n) (b : Bool) (hd : direction e=direction f)
    (he : Grid.ends e b=Grid.ends f b) : e=f := by
  rcases e with ⟨i,j⟩|⟨i,j⟩ <;> rcases f with ⟨k,t⟩|⟨k,t⟩ <;> cases b <;>
    simp_all [direction,Grid.ends,Grid.source,Grid.target,Prod.ext_iff]

def centerEnd (n : ℕ) (axes : Bool×Bool) : Grid.Incident (n+2) (center n) :=
  match axes with
  | (false,false) => ⟨(.inl (⟨1,by omega⟩,⟨1,by omega⟩),false),rfl⟩
  | (false,true) => ⟨(.inl (⟨1,by omega⟩,⟨0,by omega⟩),true),rfl⟩
  | (true,false) => ⟨(.inr (⟨1,by omega⟩,⟨1,by omega⟩),false),rfl⟩
  | (true,true) => ⟨(.inr (⟨0,by omega⟩,⟨1,by omega⟩),true),rfl⟩

def directionPair {n : ℕ} (p : Grid.Incident (n+2) (center n)) : Bool×Bool :=
  (direction p.1.1,p.1.2)

theorem direction_center (n : ℕ) (axes : Bool×Bool) : directionPair (centerEnd n axes)=axes := by
  rcases axes with ⟨a,b⟩; cases a <;> cases b <;> rfl

def split (n h : ℕ) : Split (Grid.Incident (n+2) (center n)) Bool h h where
  side := {
    toFun := directionPair
    invFun := centerEnd n
    right_inv := direction_center n
    left_inv := by
      intro p
      let z := centerEnd n (directionPair p)
      have he := direction_center n (directionPair p)
      have he₂ := congrArg Prod.snd he
      change z.val.2=p.val.2 at he₂
      apply Subtype.ext
      exact Prod.ext (same_edge _ _ _ (congrArg Prod.fst he) ((he₂ ▸ z.2).trans p.2.symm)) he₂ }
  index := Equiv.prodComm _ _

def wire (n h : ℕ) (v : V n) (p : Port n h v) : Wire n h := (p.1.val.1,p.2)

theorem cover (n h : ℕ) (e : Wire n h) : ∃v p,wire n h v p=e :=
  ⟨Grid.ends e.1 false,(⟨(e.1,false),rfl⟩,e.2),rfl⟩

def weights (n h : ℕ) (v : V n) : Port n h v→ℕ :=
  if he : v=center n then he.symm ▸ (split n h).weights else fun _ => 0

def size (n h : ℕ) := 2*h*(n+3)*(n+2)

theorem cardinalities (n h : ℕ) (v : V n) :
    Fintype.card (V n)=(n+3)^2 ∧ Fintype.card (Wire n h)=size n h ∧
    Fintype.card (Port n h v)≤4*h ∧ Fintype.card (Fin h→Bool)=2^h := by
  have hd := Grid.degree_at_most_four (n+2) v
  rw [Nat.card_eq_fintype_card] at hd
  refine ⟨?_,?_,?_,by simp⟩
  · simp [V,Grid.Vertex,pow_two]
  · simp [Wire,Edge,Grid.Edge,size]; ring
  · simpa [Port] using Nat.mul_le_mul_right h hd

theorem state (n h b : ℕ) :
    let Z := stateSum (wire n h) (weights n h) h b
    Z≠0 ∧ padicValNat 2 Z=b*(n+3)^2 ∧
    (b*(n+3)^2<creation h b → (Z:ZMod (2^creation h b))≠0) := by
  have he := (cardinalities n h (center n)).1
  obtain ⟨hn,hv⟩ := global_valuation (wire n h) (cover n h) (weights n h) h b
  refine ⟨hn,hv.trans (by rw [he]),fun hp => global_visible _ (cover n h) _ _ _ _ ?_⟩
  rwa [he]

open scoped Classical in
set_option maxHeartbeats 900000 in
theorem local_promises (n h b : ℕ) (v : V n) (x : Port n h v→Bool) :
    let d := weights n h v
    value h d x≠0 ∧ padicValNat 2 (value h d x)=ones x ∧
    ((∑z : Port n h v→Bool,value h d z:ℕ):ZMod 2)=1 ∧
    (value h d x : ZMod (2^(4*h+1)))=∏p,(unary (d p) (x p):ZMod (2^(4*h+1))) := by
  classical
  have hn := local_nonzero _ (cardinalities n h v).2.2.1 (weights n h v) x
  exact ⟨hn.1,hn.2,local_total _ _,(canonical _ b _ _).2⟩

def centerTable (n h b : ℕ) (R : Type*) [Semiring R] : Matrix (Bool×Fin h→Bool) (Bool×Fin h→Bool) R :=
  fun x y => (2^b*value h (weights n h (center n)) ((split n h).combine x y):ℕ)

theorem center_table (n h b : ℕ) (R : Type*) [Semiring R] : centerTable n h b R=(split n h).table R b := by
  have he : weights n h (center n)=(split n h).weights := by simp [weights]
  ext x y; simp only [centerTable,he,Split.table]

theorem rank_jump (n h b p : ℕ) (hp : creation h b<p) :
    Factors (centerTable n h b (ZMod (2^creation h b))) 1 ∧
    ∀k,Factors (centerTable n h b (ZMod (2^p))) k→q h≤k := by
  simp only [center_table]; exact source_jump (split n h) b p hp

theorem source_budgets (n h b : ℕ) (hn : 1≤n) (hh : 0<h) (hb : b≤h) (hsize : h≤(n+3)^8) :
    rootActive (size n h) ∧ (4*h:ℝ)≤(size n h:ℝ)^(9/10:ℝ) ∧ creation h b≤6*size n h := by
  let R := n+3
  have hR : 4≤R := by dsimp [R]; omega
  have hM : h*R^2≤size n h := by dsimp [R,size]; nlinarith [Nat.zero_le (n*n*h)]
  have hm : 16≤size n h := by
    have hhR : 16≤R^2 := by nlinarith [Nat.mul_le_mul hR hR]
    exact (hhR.trans (Nat.le_mul_of_pos_left _ hh)).trans hM
  have hR10 : 4^10≤R^10 := Nat.pow_le_pow_left hR 10
  have hd : (4*h)^10≤(size n h)^9 := by
    calc
      _=4^10*h*h^9 := by ring
      _≤R^10*R^8*h^9 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hR10 hsize)
      _=(h*R^2)^9 := by ring
      _≤_ := Nat.pow_le_pow_left hM 9
  refine ⟨active_of_sixteen hm,by simpa only [Nat.cast_mul,Nat.cast_ofNat] using degree_real hd,?_⟩
  have hsmall : h≤size n h := le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0<R^2)) hM
  unfold creation; omega

#print axioms state
#print axioms local_promises
#print axioms rank_jump
#print axioms source_budgets

end Paper7.Placement.Square

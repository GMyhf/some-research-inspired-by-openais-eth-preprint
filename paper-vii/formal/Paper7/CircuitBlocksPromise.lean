import Paper7.CircuitBlocksRankFactor

/-! Independent state restrictions and a joint diagonal promise yield
different exact separation dimensions. -/

namespace Paper7.CircuitBlocks.Channels
open Matrix
open scoped Matrix BigOperators
variable {F W : Type} [Field F] [DecidableEq W]

def equality (U V : Finset W) : Matrix U V F := fun x y => if x.val=y.val then 1 else 0

theorem box_rank (U V : Finset W) : (equality (F:=F) U V).rank=(U∩V).card := by
  classical
  let T := ↥(U∩V)
  let L : Matrix U T F := fun x j => if x.val=j.val then 1 else 0
  let R : Matrix T V F := fun j y => if j.val=y.val then 1 else 0
  have fac : equality U V=L*R := by
    ext x y
    rw [Matrix.mul_apply]
    by_cases h : x.val=y.val
    · let z : T := ⟨x.val,Finset.mem_inter.mpr ⟨x.property,h.symm ▸ y.property⟩⟩
      rw [Finset.sum_eq_single z]
      · simp [equality,L,R,z,h]
      · intro j _ neq
        have diff : x.val≠j.val := fun e => neq (Subtype.ext e.symm)
        simp [L,diff]
      · simp
    · rw [Finset.sum_eq_zero]
      · exact if_neg h
      · intro j _
        by_cases eq : x.val=j.val
        · have diff : j.val≠y.val := fun e => h (eq.trans e)
          simp [R,diff]
        · simp [L,eq]
  apply Nat.le_antisymm
  · rw [fac]
    simpa [T] using (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width
  · let M := equality (F:=F) U V
    obtain ⟨A,B,H⟩ := split_rank M
    let incL (z : T) : U := ⟨z.val,(Finset.mem_inter.mp z.property).1⟩
    let incR (z : T) : V := ⟨z.val,(Finset.mem_inter.mp z.property).2⟩
    let C : Matrix T (Fin M.rank) F := fun z i => A (incL z) i
    let D : Matrix (Fin M.rank) T F := fun i z => B i (incR z)
    have iden : (1 : Matrix T T F)=C*D := by
      ext x y
      have entry := congrFun (congrFun H (incL x)) (incR y)
      rw [Matrix.one_apply,Matrix.mul_apply]
      rw [Matrix.mul_apply] at entry
      have iff : x=y ↔ x.val=y.val := Subtype.ext_iff
      simpa only [M,equality,incL,incR,C,D,iff] using entry
    have qr : (1 : Matrix T T F).rank≤M.rank := rank_min ⟨C,D,iden⟩
    simpa [T] using qr

theorem diagonal [Fintype W] [Nonempty W] :
    promiseRank (fun x y : W => x=y) (fun x y : W => if x=y then (1:F) else 0)=1 := by
  classical
  let K : Matrix W W F := fun x y => if x=y then 1 else 0
  obtain ⟨existsM,lower⟩ := promise_min (fun x y : W => x=y) K
  let A : Matrix W W F := fun _ _ => 1
  have agree : Agrees (fun x y : W => x=y) K A := by intro x y h; simp [A,K,h]
  have one : Separated A 1 := ⟨fun _ _ => 1,fun _ _ => 1,by ext; simp [A,Matrix.mul_apply]⟩
  have upper := lower A 1 agree one
  change promiseRank _ K=1
  apply Nat.le_antisymm upper
  by_contra! low
  have z : promiseRank (fun x y : W => x=y) K=0 := by omega
  obtain ⟨M,h,sep⟩ := existsM
  rw [z] at sep
  obtain ⟨L,R,fac⟩ := sep
  let x := Classical.choice (inferInstance : Nonempty W)
  have e := h x x rfl
  rw [fac,Matrix.mul_apply] at e
  simp [K] at e

theorem trace_count {U V : Type} [DecidableEq U] [DecidableEq V]
    (l : State w→U) (r : State w→V) :
    (Finset.univ.image (fun x => (l x,r x))).card≤2^w := by
  simpa [State] using (Finset.card_image_le (s:=Finset.univ) (f:=fun x => (l x,r x)))

end Paper7.CircuitBlocks.Channels
#print axioms Paper7.CircuitBlocks.Channels.box_rank
#print axioms Paper7.CircuitBlocks.Channels.diagonal

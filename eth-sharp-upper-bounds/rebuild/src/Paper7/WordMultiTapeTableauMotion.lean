import Paper7.WordMultiTapeTableauPorts

/-! The next head mark is computed from the previous source position
and the actual encoded left, stay or right instruction. Boundary
indices use equality of nonnegative coordinates before displacement. -/
namespace Paper7.WordSimulation.MultiTape.UniformTableau
open CounterCode.Stmt.Emitter BooleanTree

theorem branch_value (x y : Term d) (a b : Formula d) (v : Fin d→ℕ) (m : ℤ→Bool) :
    (Formula.branch x y a b).value v m=(if x.eval v=y.eval v then a.value v m else b.value v m):=by
  simp only [Formula.value,Formula.tree];split <;> rfl
theorem branch_safe (x y : Term d) (a b : Formula d) (v : Fin d→ℕ) (t : ℕ) (left : a.safe v t) (right : b.safe v t) :
    (Formula.branch x y a b).safe v t:=by simp only [Formula.safe,Formula.tree];split <;> assumption

def whenMove (dir : Fin 3) (p i : Term d) (on_ : Formula d) : Formula d:=
  if dir=0 then .branch p (i.plus (.constant 1)) on_ (.fixed false)
  else if dir=1 then .branch p i on_ (.fixed false)
  else .branch (p.plus (.constant 1)) i on_ (.fixed false)

theorem movement (dir : Fin 3) (p i : Term d) (on_ : Formula d) (v : Fin d→ℕ) (m : ℤ→Bool) :
    (whenMove dir p i on_).value v m=true ↔ (p.eval v:ℤ)+displacement dir=(i.eval v:ℤ) ∧ on_.value v m=true:=by
  have off : (Formula.fixed false : Formula d).value v m=false:=rfl
  fin_cases dir <;> simp [whenMove,branch_value,off,Term.plus,Term.eval,Bin.eval,displacement] <;> omega

theorem move_safe (dir : Fin 3) (p i : Term d) (on_ : Formula d) (v : Fin d→ℕ) (t : ℕ) (safe : on_.safe v t) :
    (whenMove dir p i on_).safe v t:=by unfold whenMove;split <;> (try split) <;> exact branch_safe _ _ _ _ _ _ safe trivial

def arriving {q : ℕ} (base W i : Term d) (j : Fin k) (B : ℕ) : Formula d:=
  .any W (let p:=Term.var (Fin.last d)
    Formula.oneOf ((List.finRange 3).map (fun dir=>whenMove dir p i.up
      (Formula.binary (· && ·) (.bit (laneTerm q base.up W.up (.inl j : Lane k B) p))
        (.bit (actionTerm base.up W.up (.inr (j,dir) : Answer q k B)))))))

theorem arrived (q B : ℕ) (base W idx : Term d) (v : Fin d→ℕ) (i : Fin (W.eval v)) (target : idx.eval v=i.val)
    (j : Fin k) (m : ℤ→Bool) (o : ℤ) (C : Config q k B) (a : Action q k B) (old : content (base.eval v) (W.eval v) m o C)
    (active : ∀z,m (actionLoc (base.eval v) (W.eval v) z)=actionBits a z) (visible : Visible o (W.eval v) C) :
    (arriving (q:=q) base W idx j B).value v m=decide (C.head j+displacement (a.move j)=position o i):=by
  apply Bool.eq_iff_iff.mpr
  simp only [arriving,Formula.any_value,List.any_eq_true,List.mem_range,Formula.one_value,List.mem_map,List.mem_finRange,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨p,small,_,⟨dir,rfl⟩,seen⟩
    obtain ⟨motion,fields⟩:=(movement ..).mp seen
    simp only [Term.eval,extend,Fin.lastCases_last,Term.lifted,target] at motion
    simp only [Formula.binary_value,bit_value,lane_value,act_value,Term.lifted,Term.eval,extend,Fin.lastCases_last,
      Bool.and_eq_true,active,actionBits,decide_eq_true_eq] at fields
    let pos : Fin (W.eval v):=⟨p,small⟩
    have head :=old (.inr (.inl j,pos))
    change m (laneLoc q _ _ (.inl j : Lane k B) p)=decide (C.head j=position o pos) at head
    rw [head,decide_eq_true_eq] at fields
    rw [fields.1,fields.2];dsimp [position,pos];omega
  · intro arrived_
    obtain ⟨p,head⟩:=visible j
    refine ⟨p.val,p.isLt,_,⟨a.move j,rfl⟩,?_⟩
    apply (movement ..).2
    constructor
    · simp only [Term.eval,extend,Fin.lastCases_last,Term.lifted,target]
      dsimp [position] at head arrived_;omega
    · simp only [Formula.binary_value,bit_value,lane_value,act_value,Term.lifted,Term.eval,extend,Fin.lastCases_last,
        Bool.and_eq_true,active,actionBits,decide_true,and_true]
      exact (old (.inr (.inl j,p))).trans (decide_eq_true head)

theorem arriving_safe (q B : ℕ) (base W idx : Term d) (v : Fin d→ℕ) (j : Fin k) :
    (arriving (q:=q) base W idx j B).safe v (base.eval v+stride q k B (W.eval v)):=by
  apply (Formula.any_safe ..).2;intro i h
  apply (Formula.one_safe ..).2;intro f h'
  obtain ⟨dir,_,rfl⟩:=List.mem_map.mp h'
  apply move_safe
  apply (bin_safe ..).2
  let ix : Fin (W.eval v):=⟨i,h⟩
  have h1:=col_lt (base.eval v) (W.eval v) (q:=q) (.inr ((.inl j : Lane k B),ix))
  have h2:=act_lt (base.eval v) (W.eval v) (.inr (j,dir) : Answer q k B)
  have le : base.eval v+count q k B (W.eval v)≤base.eval v+stride q k B (W.eval v):=by dsimp [stride];omega
  simpa only [bit_safe,lane_value,act_value,Term.lifted,Term.eval,extend,Fin.lastCases_last,lane_loc] using And.intro (h1.trans_le le) h2

end Paper7.WordSimulation.MultiTape.UniformTableau
#print axioms Paper7.WordSimulation.MultiTape.UniformTableau.arrived

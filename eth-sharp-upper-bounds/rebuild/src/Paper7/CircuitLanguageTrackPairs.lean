import Paper7.ReductionLanguageModel

/-! Pair the tracks of an ordinary multi-track machine into synchronously
moving two-track tapes. A step of the binary machine is one step of the
original, including arbitrary writes and negative head positions. -/
namespace Paper7.CircuitLanguages.Preparation.TrackPairs
open WordSimulation.MultiTape

def index {a b : ℕ} (i : Fin a) (j : Fin b):Fin (a*b):=finProdFinEquiv (i,j)
def coordinates {a b : ℕ} (i : Fin (a*b)):Fin a×Fin b:=finProdFinEquiv.symm i
@[simp] theorem coordinates_index {a b : ℕ} (i : Fin a) (j : Fin b):coordinates (index i j)=(i,j):=finProdFinEquiv.symm_apply_apply _
@[simp] theorem index_coordinates {a b : ℕ} (i : Fin (a*b)):index (coordinates i).1 (coordinates i).2=i:=finProdFinEquiv.apply_symm_apply _

def media (C : Config q k (b*2)) : Config q (k*b) 2:=
  ⟨C.register,fun j=>C.head (coordinates j).1,fun j z h=>C.tape (coordinates j).1 z (index (coordinates j).2 h)⟩
def probe (v : Query q (k*b) 2→Bool) : Query q k (b*2)→Bool:=
  Sum.elim (v ∘ Sum.inl) (fun ⟨i,h⟩=>v (.inr (index i (coordinates h).1,(coordinates h).2)))
def action (a : Action q k (b*2)) : Action q (k*b) 2:=
  ⟨a.register,fun j h=>a.write (coordinates j).1 (index (coordinates j).2 h),fun j=>a.move (coordinates j).1⟩
def machine (M : Machine q k (b*2)) : Machine q (k*b) 2:=
  ⟨Vector.ofFn (fun i=>(M.table[code (probe (decodeKey i))]).map action)⟩

theorem readable (C : Config q k (b*2)) : probe (read (media C))=read C:=by
  funext j;rcases j with i|⟨i,h⟩
  · rfl
  · change C.tape (coordinates (index i (coordinates h).1)).1 (C.head (coordinates (index i (coordinates h).1)).1) (index (coordinates (index i (coordinates h).1)).2 (coordinates h).2)=C.tape i (C.head i) h
    simp only [coordinates_index,index_coordinates]
theorem fetch (M : Machine q k (b*2)) (C : Config q k (b*2)) :
    (machine M).table[code (read (media C))]=(M.table[code (read C)]).map action:=by
  change (Vector.ofFn _)[(code (read (media C))).val]=_
  rw [Vector.getElem_ofFn]
  change (M.table.get (code (probe (decodeKey (code (read (media C))))))).map action=(M.table.get (code (read C))).map action
  rw [decode_code,readable]
theorem stopped (M : Machine q k (b*2)) (C : Config q k (b*2)) :
    (machine M).table[code (read (media C))]=none ↔ M.table[code (read C)]=none:=by
  rw [fetch,Option.map_eq_none_iff]
theorem one (M : Machine q k (b*2)) (C : Config q k (b*2)) :
    step (machine M) (media C)=media (step M C):=by
  cases hit:M.table[code (read C)] with
  | none=>rw [halted _ _ ((stopped M C).mpr hit),halted _ _ hit]
  | some a=>
    unfold step result;rw [fetch,hit]
    rfl
theorem run_exact (M : Machine q k (b*2)) (C : Config q k (b*2)) (t : ℕ) :
    run (machine M) (media C) t=media (run M C t):=by
  induction t with
  | zero=>rfl
  | succ t ih=>rw [run,ih,one,run]

def raw (ctrl : Fin q→Bool) (x : ReductionLanguages.Input) : Config q k (b*2):=
  ⟨ctrl,fun _=>0,fun i z h=>
    if hi : 0≤z ∧ z.toNat<x.1 ∧ i.val=0 then
      if h.val=0 then x.2 ⟨z.toNat,hi.2.1⟩ else decide (h.val=1)
    else false⟩

theorem coords_zero (i : Fin (k*b)) :
    i.val=0 ↔ (coordinates i).1.val=0 ∧ (coordinates i).2.val=0:=by
  have bounds:=(coordinates i).2.isLt
  have p:=congrArg Fin.val (index_coordinates i)
  change (coordinates i).2.val+b*(coordinates i).1.val=i.val at p
  constructor
  · intro h
    have product:b*(coordinates i).1.val=0:=by omega
    exact ⟨(Nat.mul_eq_zero.mp product).resolve_left (by omega),by omega⟩
  · rintro ⟨l,r⟩;simpa [l,r] using p.symm

theorem initial (M : Machine q k (b*2)) (ctrl : Fin q→Bool) (accept : Fin q) (x : ReductionLanguages.Input) :
    (ReductionLanguages.Decider.mk q (k*b) (machine M) ctrl accept).initial x=media (raw ctrl x):=by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,rfl,?_⟩;funext i z h
  change seedValue x.2 (initialCell _ i z h)=_
  by_cases neg:z<0
  · simp [initialCell,neg,ReductionLanguages.Decider.inputStart,seedValue,raw,show ¬0≤z by omega]
  · by_cases short:z.toNat<x.1
    · have nz : 0≤z:=by omega
      simp only [initialCell,if_neg neg,ReductionLanguages.Decider.inputStart,raw,nz,short,true_and]
      by_cases src:(coordinates i).1.val=0
      · have coord:=coords_zero i
        by_cases fst:(coordinates i).2.val=0
        · have src0:=coord.mpr ⟨src,fst⟩
          simp only [src0,src,fst,if_pos,dif_pos,index,finProdFinEquiv_apply_val,Nat.mul_zero,Nat.add_zero,seedValue]
          fin_cases h <;> rfl
        · have src0:i.val≠0:=fun e=>fst (coord.mp e).2
          have high : 2≤(index (coordinates i).2 h).val:=by
            change 2≤h.val+2*(coordinates i).2.val;omega
          simp [src0,src,show (index (coordinates i).2 h).val≠0 by omega,show (index (coordinates i).2 h).val≠1 by omega,seedValue]
      · have src0:i.val≠0:=fun e=>src ((coords_zero i).mp e).1
        simp [src0,src,seedValue]
    · simp [initialCell,neg,short,ReductionLanguages.Decider.inputStart,seedValue,raw]

end Paper7.CircuitLanguages.Preparation.TrackPairs
#print axioms Paper7.CircuitLanguages.Preparation.TrackPairs.initial
#print axioms Paper7.CircuitLanguages.Preparation.TrackPairs.run_exact


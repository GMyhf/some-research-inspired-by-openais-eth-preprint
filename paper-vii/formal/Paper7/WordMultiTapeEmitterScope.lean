import Paper7.WordMultiTapeEmitterKernel

/-! Three statically disjoint heads hold a remaining iteration count,
the ascending coordinate, and copy scratch. Nested programs operate
strictly above those heads and preserve all surrounding registers. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter

def countPos (w : Space K (3+d)):=w.slot ⟨0,by omega⟩
def indexPos (w : Space K (3+d)):=w.slot ⟨1,by omega⟩
def tempPos (w : Space K (3+d)):=w.slot ⟨2,by omega⟩
def inner (w : Space K (3+d)):=w.later 3 d le_rfl
def names (p : Fin k→Fin K) (w : Space K (3+d)) : Fin (k+1)→Fin K:=Fin.lastCases (indexPos w) p
def extend (v : Fin k→ℕ) (j : ℕ) : Fin (k+1)→ℕ:=Fin.lastCases j v

theorem separate (w : Space K (3+d)) : countPos w≠indexPos w ∧ countPos w≠tempPos w ∧ indexPos w≠tempPos w:=by
  have inject:=w.injective
  exact ⟨fun e=>by have h:=congrArg Fin.val (inject e);change 0=1 at h;omega,
    fun e=>by have h:=congrArg Fin.val (inject e);change 0=2 at h;omega,
    fun e=>by have h:=congrArg Fin.val (inject e);change 1=2 at h;omega⟩

def frame (s : Store Z K) (w : Space K (3+d)) (u j : ℕ) (os : List Z) : Store Z K:=
  ⟨fun i=>if i=countPos w then u else if i=indexPos w then j else s.reg i,s.out++os⟩

theorem frame_count (s : Store Z K) (w : Space K (3+d)) (u j : ℕ) (os : List Z) : (frame s w u j os).reg (countPos w)=u:=by simp [frame]
theorem frame_index (s : Store Z K) (w : Space K (3+d)) (u j : ℕ) (os : List Z) : (frame s w u j os).reg (indexPos w)=j:=by simp [frame,Ne.symm (separate w).1]
theorem at_old (s : Store Z K) (w : Space K (3+d)) (u j : ℕ) (os : List Z) (p : Fin k→Fin K) (below : Before p w) (i : Fin k) :
    (frame s w u j os).reg (p i)=s.reg (p i):=by
  simp [frame,countPos,indexPos,Below below]

theorem frame_names (s : Store Z K) (w : Space K (3+d)) (u j : ℕ) (os : List Z) (p : Fin k→Fin K) (below : Before p w) :
    (frame s w u j os).reg ∘ names p w=extend (s.reg ∘ p) j:=by
  funext a;refine Fin.lastCases ?_ (fun i=>?_) a
  · simp [names,extend,frame_index]
  · simp [names,extend,at_old s w u j os p below]

theorem frame_clear (s : Store Z K) (w : Space K (3+d)) (u j : ℕ) (os : List Z) (clear : Clear s w) : Clear (frame s w u j os) (inner w):=by
  intro i
  have different (o : ℕ) (lo : o<3) : (inner w).slot i≠w.slot ⟨o,by omega⟩:=by
    intro e;have h:=congrArg Fin.val e;change w.first+3+i.val=w.first+o at h;omega
  simp only [frame,countPos,indexPos,if_neg (different 0 (by omega)),if_neg (different 1 (by omega))]
  have remaining:=clear ⟨3+i.val,by have:=i.isLt;omega⟩
  change s.reg ⟨w.first+(3+i.val),_⟩=0 at remaining
  change s.reg ⟨w.first+3+i.val,_⟩=0
  simpa only [Nat.add_assoc] using remaining

theorem nested (w : Space K (3+d)) (p : Fin k→Fin K) (below : Before p w): Before (names p w) (inner w):=by
  intro a;refine Fin.lastCases ?_ (fun i=>?_) a
  · simp only [names,Fin.lastCases_last,indexPos,Space.slot,inner,Space.later];omega
  · simp only [names,Fin.lastCases_castSucc,inner,Space.later];have:=below i;omega

theorem frame_set_count (s : Store Z K) (w : Space K (3+d)) (u j v : ℕ) (os : List Z) :
    (frame s w u j os).set (countPos w) v=frame s w v j os:=by
  apply Store.extensional
  · intro i;by_cases e : i=countPos w <;> simp [frame,Store.set,update,e]
  · rfl

theorem frame_set_index (s : Store Z K) (w : Space K (3+d)) (u j v : ℕ) (os : List Z) :
    (frame s w u j os).set (indexPos w) v=frame s w u v os:=by
  apply Store.extensional
  · intro i;by_cases e : i=indexPos w
    · subst i;simp [frame,Store.set,update,Ne.symm (separate w).1]
    · simp [frame,Store.set,update,e]
  · rfl

theorem frame_write (s : Store Z K) (w : Space K (3+d)) (u j : ℕ) (os xs : List Z) :
    write (frame s w u j os) xs=frame s w u j (os++xs):=by simp [frame,write,List.append_assoc]

theorem frame_zero (s : Store Z K) (w : Space K (3+d)) (os : List Z) (clean : Clear s w) :
    frame s w 0 0 os=write s os:=by
  apply Store.extensional
  · intro i;by_cases c : i=countPos w
    · subst i;simpa [frame,write] using (clean ⟨0,by omega⟩).symm
    · by_cases x : i=indexPos w
      · subst i;simpa [frame,write,c] using (clean ⟨1,by omega⟩).symm
      · simp [frame,write,c,x]
  · rfl

theorem frame_limit (s : Store Z K) (w : Space K (3+d)) (u j N : ℕ) (os : List Z) (p : Fin k→Fin K)
    (below : Before p w) (bound : Limited s p N) (small : j≤N) : Limited (frame s w u j os) (names p w) N:=by
  intro i
  have at_:=congrFun (frame_names s w u j os p below) i
  change (frame s w u j os).reg (names p w i)=extend (s.reg ∘ p) j i at at_
  rw [at_];refine Fin.lastCases ?_ (fun l=>?_) i
  · simpa [extend] using small
  · simpa [extend] using bound l

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.frame_limit

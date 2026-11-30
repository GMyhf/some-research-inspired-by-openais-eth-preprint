import Paper7.WordMemoryPublicSortTrace

/-! The public address events act on exactly the slice specified by the
original network. Neighboring processor and auxiliary data survive.
This identifies every sorting output with the old Batcher semantics. -/
namespace Paper7.WordSimulation.Bitonic.PublicTrace

theorem interpreted [LinearOrder α] {k : ℕ} (N : Net k) (base : ℕ) (p x : ℕ→α)
    (source:∀i<slots k,x (base+i)=p i):
    (∀i<slots k,execute (trace N base) x (base+i)=N.run p i) ∧
      ∀i,(i<base ∨ base+slots k≤i)→execute (trace N base) x i=x i:=by
  induction N generalizing base p x with
  | id=>exact ⟨source,fun _ _=>rfl⟩
  | seq a b ha hb=>
    let y:=execute (trace a base) x
    obtain ⟨first_,kept⟩:=ha base p x source
    obtain ⟨last,saved⟩:=hb base (a.run p) y first_
    rw [trace,append_run];exact ⟨last,fun i outside=>(saved i outside).trans (kept i outside)⟩
  | @cross k=>
    let h:=slots k
    obtain ⟨value_,same⟩:=pair_values base h h le_rfl x
    constructor
    · intro i hi;change i<h+h at hi
      change execute (partialCross base h h) x (base+i)=joinAt h _ _ i
      by_cases small:i<h
      · rw [joinAt,if_pos small,(value_ i small).1,source i (by change i<h+h;omega),show base+h+i=base+(i+h) by omega,source (i+h) (by change i+h<h+h;omega)]
      · let j:=i-h
        have hj:j<h:=by dsimp [j];omega
        have eq:base+i=base+h+j:=by dsimp [j];omega
        rw [joinAt,if_neg small,eq,(value_ j hj).2,source j (by change j<h+h;omega),show base+h+j=base+(j+h) by omega,source (j+h) (by change j+h<h+h;omega)]
    · intro i hi;change i<base ∨ base+(h+h)≤i at hi
      exact same i (by omega) (by omega)
  | @reverseRight k=>
    let h:=slots k
    constructor
    · intro i hi;change i<h+h at hi
      change (Event.reverse (base+h) h).apply x (base+i)=joinAt h p _ i
      by_cases lo:i<h
      · rw [joinAt,if_pos lo,Event.apply,if_neg (by omega)];exact source _ (by change i<h+h;omega)
      · let j:=i-h
        have hj:j<h:=by dsimp [j];omega
        have idx:h-1-j+h<h+h:=by omega
        rw [joinAt,if_neg lo,Event.apply,if_pos (by omega)]
        change x (base+h+(h-1-(base+i-(base+h))))=p (h-1-j+h)
        rw [show base+h+(h-1-(base+i-(base+h)))=base+(h-1-j+h) by dsimp [j];omega]
        exact source _ idx
    · intro i hi;change i<base ∨ base+(h+h)≤i at hi
      change (Event.reverse (base+h) h).apply x i=_
      rw [Event.apply,if_neg (by omega)]
  | @half k a b ha hb=>
    let h:=slots k
    let y:=execute (trace a base) x
    obtain ⟨left_,kept⟩:=ha base p x (fun i hi=>source i (by change i<h+h;change i<h at hi;omega))
    have srcRight (i : ℕ) (hi:i<h):y (base+h+i)=p (i+h):=by
      rw [show y (base+h+i)=x (base+h+i) from kept _ (Or.inr (by change base+h≤_;omega)),show base+h+i=base+(i+h) by omega]
      exact source _ (by change i+h<h+h;omega)
    obtain ⟨right_,saved⟩:=hb (base+h) (fun i=>p (i+h)) y srcRight
    rw [trace,append_run]
    constructor
    · intro i hi;change i<h+h at hi
      change execute (trace b (base+h)) y (base+i)=joinAt h (a.run p) (b.run (fun i=>p (i+h))) i
      by_cases lo:i<h
      · rw [joinAt,if_pos lo,saved _ (Or.inl (by omega))];exact left_ i lo
      · rw [joinAt,if_neg lo,show base+i=base+h+(i-h) by omega];exact right_ _ (by change i-h<h;omega)
    · intro i outside;change i<base ∨ base+(h+h)≤i at outside
      exact (saved i (by change i<base+h ∨ base+h+h≤i;omega)).trans (kept i (by change i<base ∨ base+h≤i;omega))

end Paper7.WordSimulation.Bitonic.PublicTrace
#print axioms Paper7.WordSimulation.Bitonic.PublicTrace.interpreted

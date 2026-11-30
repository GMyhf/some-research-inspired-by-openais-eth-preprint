import Paper7.NativeDfsScratchInterval

/-! One original standard-file transducer call uses time linear in its
actual running time and space linear in its actual visited interval.
The returned scratch heads are on the nonnegative side of the initial
origin with a bound independent of elapsed time. -/
namespace Paper7.CircuitLanguages.Preparation.Scratch.Map.FixedOrigin
open FiniteControl WordSimulation.MultiTape Relativized Relativized.Counter ReductionLanguages
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay
set_option maxHeartbeats 1000000 in
theorem record_run (D:Decider) (o:Fin D.k) (x y:Word) (t W:ℕ)
    (correct:let C:=run D.machine (D.initial (Fields.word x)) t
      D.stopped C ∧ C.head o=0 ∧ ∀z b,C.tape o z b=RawWriter.sourceCell (Fields.word y) z b)
    (space:Contained D.machine (D.initial (Fields.word x)) t W):
    let Q:=record x;let Y:=record y;let m:=device D o;let start:=m.initial (Fields.word Q)
    let H:=2*x.length+min W t+2;let R:=16*(x.length+y.length+min W t+1)
    ∃z≤20*(x.length+y.length+t+1),∃origin r,
      let S:=placed (layout D.k) (framed (externalAt Q Y Q.length 0) (blank origin)
        (fun _ _ _=>false) stop r)
      run m.machine start z=S ∧ m.stopped S ∧
      (∀i,0≤S.head i ∧ S.head i≤(H:ℤ)) ∧ Contained m.machine start z R:=by
  let n:=x.length;let h:=y.length;let U:=min W t
  let Q:=record x;let Y:=record y
  let H:=2*n+U+2;let R:=16*(n+h+U+1);let A:=2*n+U+1
  let S:=D.initial (Fields.word x);let C:=run D.machine S t
  let E:=seen (input D o) (fun _=>0) n
  let ex:=files Q [] Q.length
  let m:=device D o;let initial_:=m.initial (Fields.word Q)
  obtain ⟨halt,head,cells⟩:=correct
  have qlength:Q.length=2*n+1:=by simp [Q,record,pairs_size,n]
  have ylength:Y.length=2*h+1:=by simp [Y,record,pairs_size,h]
  have small:=narrow D x t W space
  obtain ⟨u,lu,active,_,same⟩:=Sequential.earliest D.machine S t halt
  let F:=trail D S E u
  obtain ⟨cov,range,opened_⟩:=opened D o (fun _=>0) D.control [] x [] []
  simp only [List.nil_append,List.append_nil,List.length_nil,Nat.cast_zero,zero_slide] at cov range opened_
  have base:Span E (fun _=>0) (n+U):=by
    intro i;have b:=range i
    change 0-(n:ℤ)≤E.left i ∧ E.right i≤0+(n:ℤ) at b
    change 0-((n+U:ℕ):ℤ)≤E.left i ∧ E.right i≤0+((n+U:ℕ):ℤ);omega
  have valid:=span D S E u (n+U) base (fun j hj i=>
    larger (small j (by omega)) (show min W t≤n+U by dsimp [U];omega) i)
  obtain ⟨covers,path⟩:=walked D o ex S E cov u active
  change Covers (memory (run D.machine S u)) F at covers
  change travel D o _ (framed ex (memory (run D.machine S u)) (flags F) compute _) (2*u) at path
  rw [same] at covers path
  have drop:=deliver D o ex C F halt
  have outCells (j:ℤ) (b:Fin 2):(memory C).tape o ((memory C).head o+j) b=RawWriter.sourceCell (Fields.word y) j b:=by
    change C.tape o (C.head o+j) b=_;rw [show C.head o=0 from head,zero_add];exact cells j b
  obtain ⟨cv,range',emit⟩:=enter_left D o (memory C) F Q [] y Q.length C.register covers outCells (fun _=>0) (n+U) valid
  let B:=positioned (memory C) (raised o (memory C).head h)
  let G:=expand F B.head
  let origin (i:Fin D.k):=G.right i+1
  obtain ⟨z,zlim,clear⟩:=cleaned D o (files Q Y Q.length) B G C.register (fun _=>0) (n+U+1) cv range'
  obtain ⟨end_,stopped⟩:=finish D o origin C.register Q Y
  let after_:=1+(2*h+1+(z+(Y.length+2)))
  let middle:=framed ex (memory C) (flags F) compute C.register
  have suffix:=join drop (join emit (join clear end_))
  let ret:=framed (externalAt Q Y Q.length 0) (blank origin) (fun _ _ _=>false) stop C.register
  change travel D o middle ret after_ at suffix
  let first:=3*n+4
  let fresh_:=fresh (files Q [] 0) (fun _:Fin D.k=>0) D.control
  let at_:=framed ex (memory S) (flags E) compute S.register
  change travel D o fresh_ at_ first at opened_
  have started:initial_=placed (layout D.k) fresh_:=original D o Q
  have co:Bound ex.head A:=outside_heads Q [] Q.length 0 A (by dsimp [A];omega) (by omega)
  have inc:U≤A:=by dsimp [A];omega
  have core:=in_window D o ex S E cov u A active co (fun j hj i=>larger (small j (by omega)) inc i)
  have finalHeads:Bound (placed (layout D.k) middle).head A:=by
    apply framed_heads ex C _ _ _ A co
    exact larger (small t le_rfl) inc
  have phase0:Contained m.machine initial_ first R:=by
    apply short m.machine initial_ first 0 R
    · intro i;change -(0:ℤ)≤0 ∧ (0:ℤ)≤0;omega
    · dsimp [first,R];omega
  have phase1:Contained m.machine (placed (layout D.k) at_) (2*u) R:=by
    intro j hj i;exact larger (core j hj) (show A≤R by dsimp [A,R];omega) i
  have phase2:Contained m.machine (placed (layout D.k) middle) after_ R:=by
    apply short m.machine _ after_ A R finalHeads
    dsimp only [after_,A,R];rw [ylength];omega
  have until_:run m.machine initial_ first=placed (layout D.k) at_:=by rw [started];exact opened_
  have stop1:=pieces m.machine _ _ (2*u) after_ R path phase1 phase2
  have total:=pieces m.machine _ _ first (2*u+after_) R until_ phase0 stop1
  have startRight (i:Fin D.k):0≤E.right i:=by
    change 0≤raised (input D o) (fun _=>0) n i
    by_cases hit:i=input D o <;>simp [raised,hit]
  have widths (i:Fin D.k):0≤origin i ∧ origin i≤(H:ℤ):=by
    have gr:E.right i≤F.right i:=right_grows D S E u i
    have increase:F.right i≤G.right i:=le_max_left ..
    have rr:=range' i
    change _ ∧ G.right i≤0+((n+U+1:ℕ):ℤ) at rr
    change 0≤G.right i+1 ∧ G.right i+1≤((2*n+U+2:ℕ):ℤ)
    have:=startRight i;omega
  refine ⟨first+(2*u+after_),?_,origin,C.register,?_,stopped,?_,total⟩
  · change first+(2*u+after_)≤20*(n+h+t+1)
    dsimp only [first,after_];rw [ylength];have l:U≤t:=Nat.min_le_right ..;omega
  · change run m.machine initial_ _=placed (layout D.k) ret
    rw [started];exact join opened_ (join path suffix)
  · exact fresh_positions Q Y origin C.register H (by dsimp [H];omega) widths

end Paper7.CircuitLanguages.Preparation.Scratch.Map.FixedOrigin
#print axioms Paper7.CircuitLanguages.Preparation.Scratch.Map.FixedOrigin.record_run

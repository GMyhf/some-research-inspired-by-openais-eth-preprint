import Paper7.WordMultiTapeClockRules

/-! Given the genuine previous configuration, the raw enumerated clauses
force the queried symbols, every finite-control response, and the next
complete configuration. Conversely their actual values satisfy all rules. -/
namespace Paper7.WordSimulation.MultiTape.Rules
variable {X : Type} {q k B N : ℕ}

theorem clock_truth (M : Machine q k B) (p : Ports X q k B N) (v : X→Bool) (o : ℤ) (C : Config q k B)
    (old : v ∘ p.old=pins o C) (vis : Visible o N C) :
    (∀r∈clockRules M p,Good v r) ↔ v ∘ p.key=read C ∧
      v ∘ p.command=actionBits (result M (code (read C))) ∧ v ∘ p.new=pins o (step M C) := by
  let a := result M (code (read C))
  have prior (x : Window q k B N) : v (p.old x)=pins o C x := congrFun old x
  have flag (j : Fin k) (i : Fin N) : v (p.old (.inr (.inl (j,i))))=decide (C.head j=position o i) := prior _
  have cell (j : Fin k) (i : Fin N) (h : Fin B) : v (p.old (.inr (.inr ((j,i),h))))=C.tape j (position o i) h := prior _
  have motion (j : Fin k) (i b : Fin N) (d : Fin 3) (src : C.head j=position o i) :
      decide ((i.val:ℤ)+displacement d=b.val)=decide (C.head j+displacement d=position o b) := by
    rw [src,decide_eq_decide]
    dsimp [position]
    omega
  rw [clock_ok,reads_ok,command_ok,control_ok,head_ok,data_ok]
  constructor
  · rintro ⟨get,cmd,ctrl,head,write⟩
    have key : v ∘ p.key=read C := by
      funext z
      rcases z with j|⟨j,h⟩
      · exact prior (.inl j)
      · obtain ⟨i,src⟩ := vis j
        have hit : v (p.old (.inr (.inl (j,i))))=true := (flag j i).trans (decide_eq_true src)
        exact (get j i h hit).trans ((cell j i h).trans (congrArg (fun z=>C.tape j z h) src.symm))
    rw [key] at cmd
    refine ⟨key,cmd,?_⟩
    funext z
    rcases z with j|⟨j,b⟩|⟨⟨j,b⟩,h⟩
    · exact (ctrl j).trans (congrFun cmd (.inl (.inl j)))
    · obtain ⟨i,src⟩ := vis j
      have hit : v (p.old (.inr (.inl (j,i))))=true := (flag j i).trans (decide_eq_true src)
      have dir : v (p.command (.inr (j,a.move j)))=true := (congrFun cmd (.inr (j,a.move j))).trans (decide_eq_true rfl)
      exact (head j i (a.move j) b hit dir).trans (motion j i b _ src)
    · change v (p.new (.inr (.inr ((j,b),h))))=if position o b=C.head j then a.write j h else C.tape j (position o b) h
      by_cases at_ : C.head j=position o b
      · rw [if_pos at_.symm]
        exact ((write j b h).1 ((flag j b).trans (decide_eq_true at_))).trans (congrFun cmd (.inl (.inr (j,h))))
      · rw [if_neg (Ne.symm at_)]
        exact ((write j b h).2 ((flag j b).trans (decide_eq_false at_))).trans (cell j b h)
  · rintro ⟨key,cmd,new⟩
    have after_ (z : Window q k B N) : v (p.new z)=pins o (applyAction a C) z := congrFun new z
    have output (z : Answer q k B) : v (p.command z)=actionBits a z := congrFun cmd z
    refine ⟨?_,by rw [key];exact cmd,?_,?_,?_⟩
    · intro j i h hit
      have eq := decide_eq_true_eq.mp ((flag j i).symm.trans hit)
      rw [cell,←eq]
      exact congrFun key (.inr (j,h))
    · intro j
      exact (after_ (.inl j)).trans (output (.inl (.inl j))).symm
    · intro j i d b hit dir
      have orig := decide_eq_true_eq.mp ((flag j i).symm.trans hit)
      have move : a.move j=d := decide_eq_true_eq.mp ((output (.inr (j,d))).symm.trans dir)
      have now := after_ (.inr (.inl (j,b)))
      change v (p.new (.inr (.inl (j,b))))=decide (C.head j+displacement (a.move j)=position o b) at now
      rw [move] at now
      exact now.trans (motion j i b d orig).symm
    · intro j i h
      have now := after_ (.inr (.inr ((j,i),h)))
      change v (p.new (.inr (.inr ((j,i),h))))=(if position o i=C.head j then a.write j h else C.tape j (position o i) h) at now
      constructor
      · intro hit
        have pos := decide_eq_true_eq.mp ((flag j i).symm.trans hit)
        rw [if_pos pos.symm] at now
        exact now.trans (output (.inl (.inr (j,h)))).symm
      · intro hit
        have mis := decide_eq_false_iff_not.mp ((flag j i).symm.trans hit)
        rw [if_neg (Ne.symm mis)] at now
        exact now.trans (cell j i h).symm

end Paper7.WordSimulation.MultiTape.Rules
#print axioms Paper7.WordSimulation.MultiTape.Rules.clock_truth

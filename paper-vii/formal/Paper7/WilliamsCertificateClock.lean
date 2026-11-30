import Paper7.WilliamsCertificateGuess

namespace Paper7.WilliamsHierarchy
open NativeDfsControl.Files CircuitLanguages ReductionLanguages WordSimulation.MultiTape
theorem general_stream (p:Program) (size_:ℕ→ℕ) (value:Word→Word→Bool) (T:ℕ→ℕ)
    (walk:∀x:Word,∃start,∀b:ℕ→Bool,∃t≤T x.length,
      let c:=p.observed (Fields.word x) (clip b 0 t)
      p.halt c ∧ c.register p.D.accept=value x (clip b start (size_ x.length))):
    p.Decides (fun x=>∃g:Fin (size_ x.1)→Bool,value (Fields.bits x) (List.ofFn g)=true) T:=by
  intro x
  let w:=Fields.bits x
  obtain ⟨s,go⟩:=walk w;rw [Fields.word_bits] at go
  have size:w.length=x.1:=List.length_ofFn
  have finished (b:ℕ→Bool):let c:=p.observed x (clip b 0 (T x.1))
      p.halt c ∧ c.register p.D.accept=value w (clip b s (size_ x.1)):=by
    obtain ⟨t,h,stop,val⟩:=go b;rw [size] at h val
    dsimp only;rw [paddedTrace _ _ _ _ _ h stop];exact ⟨stop,val⟩
  refine ⟨fun f=>by have done_:=(finished (extend f)).1;rw [extension] at done_;exact done_,?_⟩
  constructor
  · rintro ⟨f,_,yes⟩;have ans:=(finished (extend f)).2;rw [extension] at ans
    exact ⟨fun i=>extend f (s+i.val),ans ▸ yes⟩
  · rintro ⟨g,yes⟩
    let b:=fun i:ℕ=>extend g (i-s)
    have seq:clip b s (size_ x.1)=List.ofFn g:=by
      unfold clip;congr 1;funext i;dsimp [b];rw [Nat.add_sub_cancel_left];exact dif_pos i.isLt
    have val:=(finished b).2;rw [seq,yes] at val
    exact ⟨fun i=>b (0+i.val),(finished b).1,val⟩
end Paper7.WilliamsHierarchy
#print axioms Paper7.WilliamsHierarchy.general_stream

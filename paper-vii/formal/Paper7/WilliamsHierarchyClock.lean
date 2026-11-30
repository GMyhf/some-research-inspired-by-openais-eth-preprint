import Paper7.WilliamsHierarchyStream
import Paper7.WilliamsHierarchyPackedCheck

namespace Paper7.WilliamsHierarchy
open WordSimulation.MultiTape CircuitLanguages ReductionLanguages NativeDfsControl.Files
def projected (value:Word→Bool) (x:Input):Prop:=
  ∃v:Fin (block (Fields.bits x))→Bool,value (medium (Fields.bits x) (List.ofFn v))=true
def extend {n:ℕ} (f:Fin n→Bool) (i:ℕ):Bool:=if h:i<n then f ⟨i,h⟩ else false
theorem extension (f:Fin n→Bool):clip (extend f) 0 n=List.ofFn f:=by
  unfold clip;congr 1;funext i;simp [extend,i.isLt]
theorem paddedTrace (p:Program) (x:Input) (b:ℕ→Bool) (t n:ℕ) (h:t≤n) (stop:p.halt (p.observed x (clip b 0 t))):
    p.observed x (clip b 0 n)=p.observed x (clip b 0 t):=by
  rw [show n=t+(n-t) by omega,clip_add];unfold Program.observed at stop ⊢;rw [p.follow_append,p.padding _ stop]
theorem largerClock (p:Program) (L:Language) (T:ℕ→ℕ) (works:p.Decides L T) (x:Input) (n:ℕ) (h:T x.1≤n):
    p.acceptsWithin x n↔L x:=by
  obtain ⟨all_,good⟩:=works x;constructor
  · rintro ⟨f,_,yes⟩
    let b:=extend f;let g:=fun j:Fin (T x.1)=>b j.val
    have eq_:clip b 0 (T x.1)=List.ofFn g:=by simp [clip,g]
    have stop:p.halt (p.observed x (clip b 0 (T x.1))):=eq_ ▸ all_ g
    have taken:=paddedTrace p x b (T x.1) n h stop;rw [extension,eq_] at taken
    exact good.mp ⟨g,all_ g,taken ▸ yes⟩
  · intro ok;obtain ⟨f,ret⟩:=good.mpr ok;exact p.early x n _ (List.length_ofFn.trans_le h) ret
theorem of_stream (p:Program) (value:Word→Bool) (T:ℕ→ℕ)
    (walk:∀x:Word,∃start,∀b:ℕ→Bool,∃t≤T x.length,
      let c:=p.observed (Fields.word x) (clip b 0 t)
      p.halt c ∧ c.register p.D.accept=value (medium x (clip b start (block x)))):
    p.Decides (projected value) T:=by
  intro x
  let w:=Fields.bits x
  obtain ⟨s,go⟩:=walk w;rw [Fields.word_bits] at go
  have size:w.length=x.1:=List.length_ofFn
  have finished (b:ℕ→Bool):let c:=p.observed x (clip b 0 (T x.1))
      p.halt c ∧ c.register p.D.accept=value (medium w (clip b s (block w))):=by
    obtain ⟨t,h,stop,val⟩:=go b;rw [size] at h
    dsimp only;rw [paddedTrace _ _ _ _ _ h stop];exact ⟨stop,val⟩
  refine ⟨fun f=>by have done_:=(finished (extend f)).1;rw [extension] at done_;exact done_,?_⟩
  constructor
  · rintro ⟨f,_,yes⟩;have ans:=(finished (extend f)).2;rw [extension] at ans
    exact ⟨fun i=>extend f (s+i.val),ans ▸ yes⟩
  · rintro ⟨g,yes⟩
    let b:=fun i:ℕ=>extend g (i-s)
    have seq:clip b s (block w)=List.ofFn g:=by
      unfold clip;congr 1;funext i;dsimp [b];rw [Nat.add_sub_cancel_left];exact dif_pos i.isLt
    have val:=(finished b).2;rw [seq,yes] at val
    exact ⟨fun i=>b (0+i.val),(finished b).1,val⟩
theorem exponentialCap (A e B f:ℕ):∃K:ℕ,∀n:ℕ,
    A*(n+2^(n+1)+1)^e+1+(2*2^(n+1)+2+1)+B*(2^(n+1)+n+2)^f≤2^(K*(n+1)):=by
  have P:PolyBound (fun y=>A*(y+y+1)^e+1+(2*y+2+1)+B*(y+y+2)^f):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨c,d,pay⟩:=P;refine ⟨c+2*d,?_⟩;intro n;let y:=2^(n+1)
  have ny:n≤y:=by exact (Nat.le_succ n).trans (Nat.lt_two_pow_self.le)
  have low:A*(n+y+1)^e+1+(2*y+2+1)+B*(y+n+2)^f≤A*(y+y+1)^e+1+(2*y+2+1)+B*(y+y+2)^f:=by gcongr
  have y1:y+1≤2^(2*(n+1)):=by
    have yy:1≤y:=Nat.one_le_pow _ _ (by decide)
    have r:y+1≤2*y:=by omega
    apply r.trans;change 2*2^(n+1)≤_;rw [←pow_succ'];apply Nat.pow_le_pow_right Nat.zero_lt_two;omega
  have cc:c≤2^(c*(n+1)):=Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_mul_of_pos_right c (Nat.succ_pos _)))
  apply low.trans ((pay y).trans _)
  calc c*(y+1)^d≤2^(c*(n+1))*(2^(2*(n+1)))^d:=Nat.mul_le_mul cc (Nat.pow_le_pow_left y1 d)
       _=2^((c+2*d)*(n+1)):=by rw [←pow_mul,←pow_add];congr 1;ring
end Paper7.WilliamsHierarchy
#print axioms Paper7.WilliamsHierarchy.largerClock
#print axioms Paper7.WilliamsHierarchy.of_stream

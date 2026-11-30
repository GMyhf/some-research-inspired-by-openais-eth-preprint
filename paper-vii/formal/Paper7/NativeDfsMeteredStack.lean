import Paper7.NativeDfsHistoryOriginal
/-! Explicit accounting at the physical stack transitions. A suspended
block counts the calls it has already made and the maximum number of
simultaneous saved callers. On the physical machine all local routines
share one work origin irrespective of the number of descendants. -/
namespace Paper7.NativeDfsActive.Meter
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

abbrev Rule:=Word→Event→Prop

def Run (op:Rule) (x y:Word) (calls depth:ℕ):Prop:=
  ∃v:Evaluation op x y,v.calls≤calls ∧ v.depth≤depth

structure Block (op:Rule) (x z:Word) (calls depth:ℕ):Prop where
  finish:∀{y m d},Run op z y m d→Run op x y (calls+m) (max depth d)

theorem Run.weaken {op:Rule} {x y a b c d} (h:Run op x y a b) (k:a≤c) (l:b≤d):Run op x y c d:=by
  obtain ⟨v,hv,hd⟩:=h;exact ⟨v,hv.trans k,hd.trans l⟩

theorem Run.done {op:Rule} {x y} (h:op x (.complete y)):Run op x y 1 0:=⟨.returned h,le_rfl,le_rfl⟩

theorem Block.empty (op:Rule) (x:Word):Block op x x 0 0:=by constructor;intro y m d run_;simpa using run_

theorem Block.advance {op:Rule} {x z} (h:op x (.advance z)):Block op x z 1 0:=by
  constructor;intro y m d ⟨v,hv,hd⟩;refine ⟨.advanced h v,?_,by simpa only [Evaluation.depth,Nat.zero_max] using hd⟩
  change v.calls+1≤1+m;omega

theorem Block.descend {op:Rule} {x c p v n d} (h:op x (.descend c p)) (child:Run op c v n d):
    Block op x (resume p v) (n+1) (d+1):=by
  constructor;intro y m f ⟨later,cl,dl⟩;obtain ⟨inside,ci,di⟩:=child
  refine ⟨.descended h inside later,?_,max_le_max (Nat.add_le_add_right di 1) dl⟩
  change inside.calls+later.calls+1≤n+1+m;omega

theorem Block.join {op:Rule} {x z y n d m f} (first_:Block op x z n d) (second:Block op z y m f):
    Block op x y (n+m) (max d f):=by
  constructor;intro r a b later;simpa only [Nat.add_assoc,max_assoc] using first_.finish (second.finish later)

theorem Block.weaken {op:Rule} {x y n d m f} (h:Block op x y n d) (c:n≤m) (k:d≤f):Block op x y m f:=by
  constructor;intro r a b later;exact (h.finish later).weaken (Nat.add_le_add_right c a) (max_le_max_right b k)

structure Permit (node:Routine) (width time space:ℕ) (x:Word) (e:Event):Prop where
  source:x.length≤width
  emitted:e.code.length≤width
  ran:∃t≤time,∃w≤space,Control.Transfer node x e t w

theorem frame_width {node:Routine} {M T W:ℕ} {x y:Word} (v:Evaluation (Permit node M T W) x y):v.width≤M:=by
  induction v with
  | returned h=>exact max_le h.source h.emitted
  | advanced h _ ih=>exact max_le (max_le h.source h.emitted) ih
  | @descended x c p a y h _ _ il ir=>
    have permit:=h.emitted
    change (false::true::pair c p).length≤M at permit
    rw [List.length_cons,List.length_cons,NativeDfsLeaf.Product.pair_size] at permit
    exact max_le (max_le (max_le h.source h.emitted) (by omega)) (max_le il ir)

theorem physical (node:Routine):∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀{M T W n d x y},
    Run (Permit node M T W) x y n d → y.length≤M →
    let P:=C*((d+1)*(2*M+2)+1)^e
    ∃t≤(n+1)*(P+28*T),FileCall.Returns Z o (Fields.word x) (Fields.word y) t (P+16*W):=by
  obtain ⟨engine,A,a,step⟩:=Control.kernel node
  obtain ⟨Z,o,B,b,stack⟩:=StackFile.ordinary engine.device engine.out
  have bound:PolyBound (fun s=>B*(s+1)^b+28*(A*(2*s+1)^a)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,poly⟩:=bound
  refine ⟨Z,o,C,e,?_⟩;intro M T W n d x y used last_
  obtain ⟨v,vn,vd⟩:=used
  let L:=(d+1)*(2*M+2);let F:=A*(2*L+1)^a;let G:=B*(L+1)^b
  have Mle:M≤L:=by
    have k:2*M+2≤L:=Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _);omega
  have w:(v.depth+1)*(2*M+2)≤L:=Nat.mul_le_mul_right _ (Nat.add_le_add_right vd 1)
  obtain ⟨t,ht,ret⟩:=stack v L (F+T) (F+W) (last_.trans Mle) (by
    intro r hr;have s:=v.physical_extent M (frame_width v) r hr;exact ⟨s.1.trans w,s.2.trans w⟩) (by
    intro r _ h;obtain ⟨u,hu,k,hk,act⟩:=h.ran
    obtain ⟨t,ht,ret⟩:=step act
    have small:A*(r.caller.length+1)^a≤F:=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have x:=h.source;omega) _)
    exact ⟨t,ht.trans (Nat.add_le_add small hu),space_mono ret (Nat.add_le_add small hk)⟩)
  have pay:G+28*F≤C*(L+1)^e:=poly L
  refine ⟨t,ht.trans (Nat.mul_le_mul (Nat.succ_le_succ vn) ?_),space_mono ret ?_⟩
  · change G+28*(F+T)≤C*(L+1)^e+28*T;omega
  · change G+16*(F+W)≤C*(L+1)^e+16*W;omega

end Paper7.NativeDfsActive.Meter
#print axioms Paper7.NativeDfsActive.Meter.physical

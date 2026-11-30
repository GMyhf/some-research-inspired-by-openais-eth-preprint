import Paper7.NativeDfsExtensionController
/-! Every active and suspended physical frame is bounded in terms of the
largest source or event, independently of the total contour length. -/
namespace Paper7.NativeDfsExtension.Controller
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open NativeDfsActive.Meter (Run)
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
variable (v : Table)
structure Permit (node:Routine) (width time space:ℕ) (x:Word) (e:Event):Prop where
  source:x.length≤width
  emitted:e.code.length≤width
  ran:∃t≤time,∃w≤space,Transfer v node x e t w

theorem frame_width {node:Routine} {M T W:ℕ} {x y:Word} (v:Evaluation (Permit v node M T W) x y):v.width≤M:=by
  induction v with
  | returned h=>exact max_le h.source h.emitted
  | advanced h _ ih=>exact max_le (max_le h.source h.emitted) ih
  | @descended x c p a y h _ _ il ir=>
    have permit:=h.emitted
    change (false::true::pair c p).length≤M at permit
    rw [List.length_cons,List.length_cons,NativeDfsLeaf.Product.pair_size] at permit
    exact max_le (max_le (max_le h.source h.emitted) (by omega)) (max_le il ir)

theorem physical (node:Routine):∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀{M T W n d x y},
    Run (Permit v node M T W) x y n d → y.length≤M →
    let P:=C*((d+1)*(2*M+2)+1)^e
    ∃t≤(n+1)*(P+28*T),FileCall.Returns Z o (Fields.word x) (Fields.word y) t (P+16*W):=by
  obtain ⟨engine,A,a,step⟩:=kernel v node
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
    intro r hr;have s:=v.physical_extent M (frame_width _ v) r hr;exact ⟨s.1.trans w,s.2.trans w⟩) (by
    intro r _ h;obtain ⟨u,hu,k,hk,act⟩:=h.ran
    obtain ⟨t,ht,ret⟩:=step act
    have small:A*(r.caller.length+1)^a≤F:=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have x:=h.source;omega) _)
    exact ⟨t,ht.trans (Nat.add_le_add small hu),space_mono ret (Nat.add_le_add small hk)⟩)
  have pay:G+28*F≤C*(L+1)^e:=poly L
  refine ⟨t,ht.trans (Nat.mul_le_mul (Nat.succ_le_succ vn) ?_),space_mono ret ?_⟩
  · change G+28*(F+T)≤C*(L+1)^e+28*T;omega
  · change G+16*(F+W)≤C*(L+1)^e+16*W;omega

end Paper7.NativeDfsExtension.Controller

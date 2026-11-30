import Paper7.RegionDemandD1KernelFiles
import Paper7.NativeDfsFrameDevice
/-! Actual native D1 instruction dispatch on the regional stack.
The old kernel executes before the two output tags are interpreted. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.D1Frames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open NativeDfsActive NativeDfsActive.Control
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Frames

theorem transfer_bytes {node:Routine} {x:Word} {e:Event} {t W:ℕ} (h:Transfer node x e t W):2≤x.length:=by
  cases h with
  | nodeCall=>simp only [wrap,List.length_cons,List.length_append,ResidueSegments.unary_length];omega
  | stage=>simp only [List.length_cons,List.length_append,ResidueSegments.unary_length];omega
  | returned=>simp only [GroupReply.source,StackFile.resume,List.length_cons,NativeDfsLeaf.Product.pair_size];omega

structure Kernel (node:Routine) (i leaf:ℕ) where
  routine:Routine
  A:ℕ
  e:ℕ
  act:∀(s:Side) (ev:Event) (t W:ℕ),Transfer node s.raw ev t W→let P:=A*(s.file.length+ev.code.length+1)^e
    ∃u≤P+t,routine.takes s.file (adapt i leaf s.raw ev).code u (P+W)

theorem kernel (node:Routine) (i leaf:ℕ):Nonempty (Kernel node i leaf):=by
  obtain ⟨eng,G,g,step⟩:=Control.kernel node
  obtain ⟨Q,q,B,b,convert⟩:=callback (copy Issued.word) (adapted i leaf) eng.device eng.out
  obtain ⟨Z,o,A,a,ready⟩:=forward unpack Q q
  have poly:PolyBound (fun n=>A*(n+1)^a+1+B*(n+1)^b+G*(n+1)^g):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,c,paid⟩:=poly;refine ⟨⟨⟨Z,o⟩,C,c,?_⟩⟩
  intro s ev t W tr
  obtain ⟨z,in_,out⟩:=issued (e:=ev) (transfer_bytes tr)
  obtain ⟨u,hu,ran⟩:=step tr
  obtain ⟨v,hv,bridge⟩:=convert z u _ (by rw [in_,out];exact ran)
  rw [in_,out] at hv bridge
  obtain ⟨w,hw,exec⟩:=ready s _ v _ bridge
  let n:=s.file.length+ev.code.length;let P:=C*(n+1)^c
  have short:s.raw.length≤s.file.length:=by cases s <;>simp [Side.raw,Side.file]
  have init:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left (show s.file.length+1≤n+1 by dsimp only [n];omega) a)
  have send:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (show s.raw.length+ev.code.length+1≤n+1 by dsimp only [n];omega) b)
  have unit:=Nat.mul_le_mul_left G (Nat.pow_le_pow_left (show s.raw.length+1≤n+1 by dsimp only [n];omega) g)
  have fee:A*(n+1)^a+1+B*(n+1)^b+G*(n+1)^g≤P:=paid n
  change u≤G*(s.raw.length+1)^g+t at hu
  change v≤B*(s.raw.length+ev.code.length+1)^b+u at hv
  change w≤A*(s.file.length+1)^a+1+v at hw
  exact ⟨w,show w≤P+t by omega,space_mono exec (by
    change max (A*(s.file.length+1)^a) (B*(s.raw.length+ev.code.length+1)^b+(G*(s.raw.length+1)^g+W))≤P+W;omega)⟩

theorem adapt_size (i leaf:ℕ) (x:Word) (e:Event):(adapt i leaf x e).code.length≤8*(i+leaf+e.code.length+1):=by
  unfold adapt;split
  · simp only [Event.code,enter,Frames.save,List.length_cons,List.length_append,ResidueSegments.unary_length];omega
  · exact (emitted_size i _).trans (by omega)

theorem Kernel.one {node:Routine} {ops:Fin n→Routine} (m:Table ops) (i leaf:Fin n) (s:Kernel node i leaf)
    (sel:ops i=s.routine):∃A e:ℕ,∀{x:Word} {evt:Event} {t w:ℕ},Transfer node x evt t w→
    ∀{p},Located i x p→∀M W,let P:=A*(x.length+evt.code.length+1)^e
    P≤M→P+w≤W→Suspend.One m.routine M W (P+t) p (adapt i leaf x evt):=by
  let B:=fun d=>16*(n+d+1)
  have poly:PolyBound (fun d=>B d+1+m.A*(B d+1)^m.e+s.A*(B d+d+2)^s.e):=by
    dsimp only [B];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,fee⟩:=poly;refine ⟨A,e,?_⟩
  intro x evt t w tr p hp M W;dsimp only;intro bytes room
  let d:=x.length+evt.code.length;let L:=B d;let P:=A*(d+1)^e
  have pay:L+1+m.A*(L+1)^m.e+s.A*(L+d+2)^s.e≤P:=fee d
  have it:=i.isLt;have lt:=leaf.isLt
  have inp:p.length≤L:=(located_size hp).trans (by dsimp only [L,B,d];omega)
  have out:(adapt i leaf x evt).code.length≤L:=(adapt_size ..).trans (by dsimp only [L,B,d];omega)
  have target:P≤M:=bytes;have work:P+w≤W:=room
  have dispatch:=Nat.mul_le_mul_left m.A (Nat.pow_le_pow_left (Nat.add_le_add_right inp 1) m.e)
  have ready (z:Side) (wrd:z.raw=x) (len:z.file.length≤p.length+1):
      ∃u≤s.A*(L+d+2)^s.e+t,(ops i).takes z.file (adapt i leaf x evt).code u (s.A*(L+d+2)^s.e+w):=by
    obtain ⟨u,hu,go⟩:=s.act z evt t w (wrd.symm ▸ tr)
    rw [wrd] at go;rw [sel]
    have local_:=Nat.mul_le_mul_left s.A (Nat.pow_le_pow_left (show z.file.length+evt.code.length+1≤L+d+2 by dsimp only [d];omega) s.e)
    exact ⟨u,hu.trans (Nat.add_le_add_right local_ t),space_mono go (Nat.add_le_add_right local_ w)⟩
  have route:∃u≤m.A*(p.length+1)^m.e+(s.A*(L+d+2)^s.e+t),m.routine.takes p (adapt i leaf x evt).code u
      (m.A*(p.length+1)^m.e+(s.A*(L+d+2)^s.e+w)):=by
    cases hp with
    | entered x=>
      obtain ⟨u,hu,go⟩:=ready (.start x) rfl (by simp only [Side.file,enter,Frames.save,List.length_cons,List.length_append];omega)
      obtain ⟨z,hz,ret⟩:=entering m i x _ u _ go
      exact ⟨z,hz.trans (Nat.add_le_add_left hu _),ret⟩
    | returned r a=>
      obtain ⟨u,hu,go⟩:=ready (.reply r a) rfl (by
        simp only [Side.file,back,StackFile.resume,Frames.save,NativeDfsLeaf.Product.pair_size,List.length_cons,List.length_append];omega)
      obtain ⟨z,hz,ret⟩:=returning m i r a _ u _ go
      exact ⟨z,hz.trans (Nat.add_le_add_left hu _),ret⟩
  obtain ⟨u,hu,go⟩:=route
  have actual:=space_mono go (show m.A*(p.length+1)^m.e+(s.A*(L+d+2)^s.e+w)≤W by omega)
  exact (Suspend.One.of_return (inp.trans (by omega)) (out.trans (by omega)) actual).weaken (show 1+u≤P+t by omega)

end Paper7.RegionHierarchy.Deployment.Demand.D1Frames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.D1Frames.kernel
#print axioms Paper7.RegionHierarchy.Deployment.Demand.D1Frames.Kernel.one

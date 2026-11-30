import NativeModeExecute

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsControl.Files NativeDfsActive
open NativeDfsActive.History (maximum declarationSize)
open PermissionCoordinateInput
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def Environment.modeSource (a : Environment) :=
  (RawMenu.modeJob ⟨a.m.a,a.m.d⟩).src

/-- Physical one-mode setup carries only p and ell in its real header:
there is no supplied work scale s, degree delta, archive width, local
decoder bank, or original wire count. -/
def Environment.five_source (a : Environment) :=
  pair (pair (tally a.p) (tally (a.d+1))) a.modeSource

def Environment.shadow (a : Environment) : Environment :=
  ⟨a.m,0,0,a.p,a.d⟩

theorem shadow_descriptor (a : Environment) :
    a.shadow.descriptor=a.descriptor := rfl

theorem shadow_geometry (a : Environment) :
    a.shadow.graph.graph.raw=a.graph.graph.raw := rfl

theorem shadow_prepared :
    Prints Environment.five_source (Environment.initial ∘ Environment.shadow) := by
  let p := copy Environment.five_source
  let hd := constant Environment.five_source (tally 0)
  exact (hd.both (hd.both p.first)).both ((constant _ []).both p.second)

theorem actual_unadvised_bare (c : Nat) :
    Computes (Environment.five_source ∘ fun a : ActiveMode c=>a.a) (fun a=>a.raw.source) := by
  let sf := fun a : ActiveMode c=>a.a.shadow
  let z := fun a : ActiveMode c=>a.a.shadow.graph.source
  let pp := copy z
  have h (i : Fin 5) : Prints z (fun a=>tally (a.raw.numbers i)) := by
    fin_cases i
    · exact pp.first.first
    · exact pp.first.second.first
    · exact pp.first.second.second.first
    · exact pp.first.second.second.second.second.second.first
    · exact pp.first.second.second.second.second.second.second.first
  have bare : Prints z (fun a=>a.raw.source) :=
    (tuple_written z (fun a=>a.raw.numbers) h).both pp.second
  exact (((shadow_prepared.reindex (fun a : ActiveMode c=>a.a)).computes.then_
    (actual_root_frame.reindex sf)).then_ bare.computes)

/-- One physical mode through measured descriptor construction and the
same actual D1 local callback. Scope is the literal network contraction,
not yet the sum over all modes nor the parity predicate count. -/
theorem measured_without_parameters (c : Nat) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A e K B b C d : Nat,
      ∀ (a : ActiveMode c) (k L : Nat), SourceSyntax a.a k L →
      let P := A*(a.a.graph.E+a.a.graph.ell+declarationSize a.a.graph+1)^e
      let U := B*(NativeVertexCall.inputCap a.a.graph+1)^b
      let G := C*(a.a.five_source.length+1)^d
      ∃ t : Nat,
        (t : ℝ) ≤ G+1+(P : ℝ)*(((2^(L*k)+1)*U : Nat)+1 : ℝ)*
          (2 : ℝ)^((K : ℝ)*CircuitBlocks.fee a.a.graph.E (maximum a.a.graph)) ∧
        NativeDfsControl.FileCall.Returns Z o (Fields.word a.a.five_source)
          (Fields.word (words a.a.graph.p a.a.graph.ell
            (finiteReads a.a.graph.p a.a.graph.ell a.raw.job.original))) t
          (max G (P+4096*U)) := by
  obtain ⟨D,i,C,d,pre⟩ := actual_unadvised_bare c
  obtain ⟨V,o,A,e,K,B,b,run⟩ := NativeVertexCall.measured_d1 c
  refine ⟨call D i V,Preparation.slot i o,A,e,K,B,b,C,d,?_⟩
  intro a k L h
  dsimp only
  obtain ⟨t,ht,tape⟩ := pre a
  obtain ⟨v,hv,res⟩ := run a.raw a.a.localEval (L*k) (layout_with_syntax a.a k L h)
    rfl (Nat.succ_pos a.a.d) a.cap
  obtain ⟨w,hw,whole⟩ := NativeDfsControl.FileCall.executed D i V o _ _ _ _ _ _ _ tape res
  refine ⟨w,?_,whole⟩
  have hh : (w:ℝ)≤t+1+v := by exact_mod_cast hw
  exact hh.trans (add_le_add (add_le_add_right (by exact_mod_cast ht) 1) hv)

#print axioms measured_without_parameters
#print axioms shadow_descriptor
#print axioms shadow_geometry
#print axioms shadow_prepared
#print axioms actual_unadvised_bare
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata


set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsControl.Files NativeDfsActive
open PermissionCoordinateInput
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

/-- True direct fallback, including E=0, with no promise p≤c(E+1).
Space uses the local head-space cap U, not its 2^q time cap. For a
sharp dispatcher this branch is used only under a separately proved
small-E threshold, not for every p>E. -/
theorem measured_small_mode :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A e B b C d : Nat,
      ∀ (a : Environment) (k L : Nat), SourceSyntax a k L →
      let G := A*(a.five_source.length+1)^e
      let U := B*(NativeVertexCall.inputCap a.shadow.graph+1)^b
      let P := C*(a.shadow.graph.source.length+1)^d
      let T := (2^(L*k)+1)*U
      let job := localJob a.shadow.graph a.shadow.localEval
      ∃ t ≤ G+1+(2^a.shadow.graph.E+1)*
          (P+784*(a.shadow.graph.V+a.shadow.graph.H+1)*T),
        NativeDfsControl.FileCall.Returns Z o (Fields.word a.five_source)
          (Fields.word (words a.p (a.d+1) (finiteReads a.p (a.d+1) job.original))) t
          (max G (P+256*U)) := by
  have build : Computes Environment.five_source (fun a=>a.shadow.graph.source) :=
    shadow_prepared.computes.then_ (actual_root_frame.reindex Environment.shadow)
  obtain ⟨D,i,A,e,pre⟩ := build
  obtain ⟨V,j,B,b,local_⟩ := NativeVertexCall.actual_valid
  obtain ⟨R,r,C,d,step_⟩ := NativeDfsActive.Direct.ordinary V j
  refine ⟨call D i R,Preparation.slot i r,A,e,B,b,C,d,?_⟩
  intro a k L h
  dsimp only
  obtain ⟨t,ht,frame⟩ := pre a
  let U := B*(NativeVertexCall.inputCap a.shadow.graph+1)^b
  let T := (2^(L*k)+1)*U
  let job := localJob a.shadow.graph a.shadow.localEval
  let lay := layout_with_syntax a.shadow k L h
  have ok : job.valid V j T U := local_ _ _ _ lay
  obtain ⟨v,hv,done_⟩ := step_ job T U ok
  rw [native_reply_words job] at done_
  obtain ⟨w,hw,ret⟩ := NativeDfsControl.FileCall.executed D i R r _ _ _ _ _ _ _ frame done_
  exact ⟨w,hw.trans (Nat.add_le_add (Nat.add_le_add_right ht 1) hv),ret⟩

#print axioms measured_small_mode
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata

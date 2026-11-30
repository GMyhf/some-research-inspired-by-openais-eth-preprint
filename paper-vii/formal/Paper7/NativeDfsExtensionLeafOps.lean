import Paper7.NativeDfsExtensionArithmetic
import Paper7.NativeDfsLeafSeeds

/-! Arithmetic files for the constant, sum and product registers used by a
stopped DFS node. Its header is the same chosen modulus and current width
that accompany each of the local evaluations. -/
noncomputable section
namespace Paper7.NativeDfsExtension.Leaf
open NativeDfsControl NativeDfsControl.Files NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation
attribute [local irreducible] Prints

abbrev Cell (s : Use) := Element s.field.toProfile s.w
abbrev block (s : Use) (x : Cell s) := data s.field.toProfile x
abbrev head (s : Use) := s.source
abbrev cells (s : Use) := s.field.e*s.w
theorem width (s : Use) (x : Cell s) : (block s x).length=cells s := bit_length .. 
theorem operation {α : Type} (times : Bool) (s : α→Use) (x y : (a : α)→Cell (s a)) {src : α→Files.Word}
    (hdr : Prints src (head ∘ s)) (left : Prints src (fun a=>block (s a) (x a))) (right : Prints src (fun a=>block (s a) (y a))) :
    Prints src (fun a=>block (s a) (NativeDfsGroup.combine times (x a) (y a))) :=
  (hdr.both (left.both right)).then_ ((binary times).reindex (fun a=>(⟨s a,x a,y a⟩ : Pair)))

def parameters (s : Use) : Fin 5→ℕ := ![s.w,1,s.field.n,0,0]
theorem constant_register (one : Bool) : Prints head (fun a=>block a (if one then 1 else 0)) := by
  let args := parameters
  have ns (j : Fin 5) : Prints head (fun a=>tally (args a j)) := by
    fin_cases j
    · exact (copy head).first
    · exact constant head (tally 1)
    · exact field_count
    · exact constant head []
    · exact constant head []
  have ask := frame head (by decide:5≤252) args (fun _=>[]) ns (constant head [])
  obtain ⟨D,o,F,A,e,clk,run_⟩ := PermissionExposedSliceFile.ordinary (NativeDfsLeaf.Seed.kernel one) (by decide:5≤252) (.var 0) NativeDfsLeaf.Seed.size_
  apply ask.raw clk
  intro s
  let q := s.field
  let w := s.w
  let v := args s
  let m := memory []
  have output := run_ v []
  apply output.trans
  have dim_ : NativeDfsLeaf.Seed.field.eval v=q.e := rfl
  have count_ : NativeDfsLeaf.Seed.count.eval v=1*q.e := by
    rw [NativeDfsLeaf.Seed.count,Term.times_value,dim_];rfl
  have sz : NativeDfsLeaf.Seed.size_.eval v=NativeJetStore.size w 1 q.e := by
    rw [NativeDfsLeaf.Seed.size_,NativeJetStore.sizeT,Term.times_value,Term.times_value,dim_];rfl
  change view (rows 0 m ((NativeDfsLeaf.Seed.kernel one).rows v)) w _=_
  cases one with
  | true=>
    rw [NativeDfsLeaf.Seed.kernel,if_pos rfl,if_pos rfl,PermissionJetSeedFile.printed,count_,sz]
    have h := PermissionJetRingOne.initialized q.f q.monic q.deg w 1 0 w m (by omega)
    exact NativeJetArrayFile.represented q.f q.monic q.deg _ w 1 h.2
  | false=>
    rw [NativeDfsLeaf.Seed.kernel,if_neg (by decide:false≠true),if_neg (by decide:false≠true),zero_template,sz]
    have h := NativeJetZero.initialized q.f q.monic q.deg w 1 w m
    exact NativeJetArrayFile.represented q.f q.monic q.deg _ w 0 h.2

end Paper7.NativeDfsExtension.Leaf

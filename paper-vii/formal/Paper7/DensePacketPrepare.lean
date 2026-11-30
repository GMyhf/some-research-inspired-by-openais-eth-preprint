import Paper7.DenseCreationOwnership

/-! Write an actual streaming request from computed packet contents.
Empty rows and columns use the same record writer, and every returned
extension-ring word occupies its true fixed number of coefficient bits. -/
noncomputable section
namespace Paper7.DensePacketRing
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles
open MainUniform MainUniform.Numbers MainUniform.SumDispatch NativeValueOracle
open NativeDfsLagrange.Original
attribute [local irreducible] Computes Prints
open scoped BigOperators

theorem bank_file {α : Type} {src : α→Files.Word} (b : α→Factors.Bank)
    (width : N src (fun u => (b u).B)) (cnt : N src (fun u => (b u).N))
    (rows : Computes (key src (n:=fun u=>(b u).N)) (fun z => (b z.1).row z.2)) :
    Computes src (Factors.Bank.file ∘ b) := by
  have data_ := Records.joined_ src (fun u => (b u).N) (fun u => (b u).row) cnt rows
  apply (width.both data_).congr;intro u
  simp only [Factors.Bank.file,Factors.Bank.data,List.ofFn_eq_map,←List.flatMap_def,Function.comp_apply]

theorem seed {α : Type} {src : α→Files.Word} (p : α→Packet) (s_ : N src (Packet.s ∘ p))
    (w_ : N src (Packet.w ∘ p)) (e_ : N src (Packet.ell ∘ p)) (r_ : N src (Packet.rows ∘ p))
    (c_ : N src (Packet.cols ∘ p)) : Computes src (fun u => (⟨[],(p u).s,(p u).w,(p u).ell,(p u).cols+(p u).rows,(p u).cols⟩ : Bare.Problem).source) :=
  (constant _ []).computes.both (s_.both (w_.both (e_.both ((plus c_ r_).both c_))))

theorem prepared {α : Type} {src : α→Files.Word} (p : α→Packet) (s_ : N src (Packet.s ∘ p))
    (w_ : N src (Packet.w ∘ p)) (e_ : N src (Packet.ell ∘ p)) (r_ : N src (Packet.rows ∘ p))
    (c_ : N src (Packet.cols ∘ p))
    (row0 : Computes (key src (n:=Packet.rows ∘ p)) (fun z => (p z.1).row0.row z.2))
    (delta : Computes (key src (n:=Packet.rows ∘ p)) (fun z => (p z.1).delta.row z.2))
    (col : ∀h : Bool,Computes (key src (n:=Packet.cols ∘ p)) (fun z => ((p z.1).column h).row z.2))
    (matrix : Computes (key src (n:=fun x => (p x).rows*(p x).cols)) (fun z => (p z.1).matrix.row z.2)) :
    Computes src (fun x => (p x).input.source) := by
  let shape := fun u => (⟨[],(p u).s,(p u).w,(p u).ell,(p u).cols+(p u).rows,(p u).cols⟩ : Bare.Problem)
  have bare_ := seed p s_ w_ e_ r_ c_
  have zero : Out src (Packet.s ∘ p) (Packet.w ∘ p) (Packet.ell ∘ p) (fun _ => 0) :=
    bare_.then_ ((Bare.neutral false).computes.reindex shape)
  have bw := (zero.then_ (copy _).length_.computes).congr (fun _ => congrArg tally (RingFiles.width ..))
  have hdr := (Capped.totalize bare_).then_ ((emits_header Bare.Problem.source (by decide : 5≤252)
    (fun a => Bare.fields a 2) (Bare.measured 2) 5 le_rfl).reindex shape)
  have rows := bank_file (Packet.row0 ∘ p) bw r_ row0
  have diff := bank_file (Packet.delta ∘ p) bw r_ delta
  have cols (b : Bool) := bank_file (fun x => (p x).column b) bw c_ (col b)
  have ks := bank_file (Packet.matrix ∘ p) bw (mul r_ c_) matrix
  have bytes_ := hdr.computes.both (zero.both (r_.both (c_.both (rows.both (diff.both ((cols false).both ((cols true).both ks)))))))
  exact bytes_.both bare_.second

end Paper7.DensePacketRing
#print axioms Paper7.DensePacketRing.prepared

import Paper7.NativeMersenneCEOriginalMachine

/-! Count the scalar primitives of the same aggregation script whose
physical execution is verified. Kernel and probe reads count separately
as scalar primitives here; their ordinary-word implementations are
already included in the polynomial time of the root transducer. -/
noncomputable section
namespace Paper7.NativeMersenne.Machine
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open scoped BigOperators

def Script.operations:{k:ℕ}→Script k→(Fin k→ℕ)→ℕ
  | _,.arith ..,_=>1
  | _,.probe ..,_=>1
  | _,.mode ..,_=>1
  | _,.seq a b,v=>a.operations v+b.operations v
  | _,.each n b,v=>∑i∈Finset.range (n.eval v),b.operations (extend v i)
  | _,.branch x y a b,v=>if x.eval v=y.eval v then a.operations v else b.operations v

theorem scalar_operations (K k H P:Term l) (v:Fin l→ℕ):
    (aggregate K k H P).operations v=2+k.eval v*(2+4*k.eval v)+3*H.eval v+P.eval v:=by
  simp only [aggregate,factors,evenStep,rowModes,oddStep,Script.operations,ite_self,twice,Term.times_value,Term.lifted,
    Term.eval,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  norm_cast
  ring

theorem original_operations (K k H P:Term l) (v:Fin l→ℕ) (s:ℕ)
    (picked:k.eval v=Scale.k s) (half:H.eval v=Scale.side s/2) (selected:P.eval v=Scale.chosen s):
    (aggregate K k H P).operations v≤8*(Scale.edges s*Scale.k s+Scale.edges s):=by
  let E:=Scale.edges s;let k0:=Scale.k s;let L:=Scale.side s
  have er:0<E:=Nat.two_pow_pos _
  have p:0<Scale.blocks s:=Nat.two_pow_pos _
  have l:0<L:=Nat.two_pow_pos _
  have grid:E=64*Scale.blocks s*L:=(Scale.balanced_size s).2
  have leL:L≤E:=by
    have h:=Nat.le_mul_of_pos_left L (show 0<64*Scale.blocks s by omega)
    omega
  have size:k0≤E:=((Scale.side_room s).trans (Nat.div_le_self _ _)).trans leL
  have bp:Scale.chosen s≤E:=by
    have h:=Nat.le_mul_of_pos_right (64*Scale.blocks s) l
    change 63*Scale.blocks s≤E;omega
  rw [scalar_operations,picked,half,selected]
  change 2+k0*(2+4*k0)+3*(L/2)+Scale.chosen s≤8*(E*k0+E)
  have bound:=Nat.mul_le_mul_right k0 size
  have hh:=Nat.div_le_self L 2
  nlinarith only [bound,size,er,leL,bp,hh]

end Paper7.NativeMersenne.Machine
#print axioms Paper7.NativeMersenne.Machine.original_operations

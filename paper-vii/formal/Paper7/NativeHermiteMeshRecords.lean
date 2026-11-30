import Paper7.NativeHermiteRawWords
import Paper7.NativePhysicalStreamWords

namespace Paper7.NativeHermiteMachine.Mesh
open FinitePrecision NativeBinary NativeMoment NativePhysicalSlots.Stream

theorem blocks_split (a b:ℕ) (F:ℕ→List Bool):blocks (a+b) F=blocks a F++blocks b (fun j=>F (a+j)):=by
  rw [blocks,List.range_add,List.flatMap_append,List.flatMap_map];rfl

theorem blocks_grid (a b:ℕ) (F:ℕ→List Bool):
    blocks (a*b) F=blocks a (fun i=>blocks b (fun j=>F (i*b+j))):=by
  rw [blocks,range_blocks,List.flatMap_assoc];apply List.flatMap_congr;intro i _;rw [List.flatMap_map];rfl

theorem blocks_ext {a:ℕ} {f g:ℕ→List Bool} (same:∀j<a,f j=g j):blocks a f=blocks a g:=by
  apply List.flatMap_congr;intro i hi;exact same i (List.mem_range.mp hi)

theorem word_parts (w Q H:ℕ) (x:ℕ→ℤ) (n:ℕ→ℕ) (fit:∀i<Q,n i≤H):
    words w Q H x n=encode w 0++encode w 1++blocks Q (fun i=>encode w (x i:Word w))++
      blocks Q (fun i=>blocks H (fun j=>encode w ((if j<n i then 1 else 0:ℤ):Word w))):=by
  let F:=fun i=>encode w (image Q H x n i:Word w)
  let state_:=image_source Q H x n fit
  change blocks (2+Q+Q*H) F=_
  have pair:blocks 2 F=encode w 0++encode w 1:=by
    change F 0++(F 1++[])=_
    change encode w (image Q H x n 0:Word w)++(encode w (image Q H x n 1:Word w)++[])=_
    rw [state_.zero_,state_.one_,Int.cast_zero,Int.cast_one,List.append_nil]
  have nd:blocks Q (fun j=>F (2+j))=blocks Q (fun i=>encode w (x i:Word w)):=by
    apply blocks_ext;intro i hi;exact congrArg (fun z:ℤ=>encode w (z:Word w)) (state_.node_ i hi)
  have labels:blocks Q (fun i=>blocks H (fun j=>F (2+Q+(i*H+j))))=
      blocks Q (fun i=>blocks H (fun j=>encode w ((if j<n i then 1 else 0:ℤ):Word w))):=by
    apply blocks_ext;intro i hi;apply blocks_ext;intro j hj
    rw [←Nat.add_assoc];exact congrArg (fun z:ℤ=>encode w (z:Word w)) (state_.bit_ i hi j hj)
  rw [blocks_split (2+Q),blocks_split 2 Q,pair,nd,blocks_grid Q H,labels]
end Paper7.NativeHermiteMachine.Mesh
#print axioms Paper7.NativeHermiteMachine.Mesh.word_parts

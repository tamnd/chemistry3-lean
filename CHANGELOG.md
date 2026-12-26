# Changelog

All notable changes to chemistry3-lean are in this file. The versions follow the milestones of the handbook.

## [0.4.1] - 2026-12-27

### Added

- B1 chapter 8: the quotient of the rates of two substrates that compete for one enzyme does not depend on the amount of empty pockets.
- B1 chapter 12: in two chains that pair base by base, the shares of the partners are equal.
- E2 chapter 7: the one amount of acid above zero in clean rain.
- E2 chapter 8: the worst place of a river below a pipe.
- F7 chapter 4: each move stands once in each row and in each column of the table.
- F7 chapter 6: two different rows stand at right angles, and the sum of a row with itself is the number of the moves.
- F7 chapter 14: the number of forms is `n!` divided by the number of turns.
- I2 chapter 6: the border between high spin and low spin, from the two prices.
- I2 chapter 10: the steps of a ladder with equal places, the share of each species, and the one amount of free ligand.
- I2 chapter 11: the constant of an exchange, and what a choice of the unit does to it.
- P7 chapter 11: the half circle of a resistor and a capacitor side by side.
- P7 chapter 12: two straight lines give one current of rust, and curves of any shape give one potential at most.
- T1 chapter 7: the split of a feed has at most one answer from 0 to 1, and the test at the two ends says when there is one.

## [0.4.0] - 2026-12-25

### Added

- Three new libraries: `I2`, Coordination Chemistry, `P7`, Electrochemistry, and `T1`, Chemical Engineering Principles.
- B1 chapter 3: the mean charge of a molecule falls with the pH. It is zero at one pH at most, and at exactly one when there are groups of both kinds.
- B1 chapter 8: the share of the full pockets with and without the products, and the formula for a whole run.
- E2 chapter 4: a helper drops out of the sum of a round exactly when it comes back in its first form.
- F7 chapter 5: the sum of the diagonal does not depend on the arrows.
- F7 chapter 9: the rule of the zero integral, and the rule of mutual exclusion.
- P7 chapter 9: two waits in a row add up, and the steady stream to a ball.
- T1 chapter 12: the yearly payment that brings a loan to zero, and the slopes at the point of the lowest cost.
- F7 chapter 6: no move changes the mean over all moves, and the mean is zero when only zero stays.
- F7 chapter 7: the mean of the characters is the number of independent patterns that no move changes.
- F7 chapter 13: a turn that brings a flat lattice onto itself has the order 1, 2, 3, 4 or 6.
- I2 chapter 3: the rule of counting forms with turns, and the numbers 2 and 3 for four A and two B on the octahedron and the hexagon, and 30 for six different ligands.
- I2 chapter 4: the factors -4/9 and -8/9 of the tetrahedron and the cube.
- P7 chapter 3: the potential round an ion in its cloud is the screened one, and with a potential that dies away and a point charge in the middle there is no other.
- P7 chapter 5: equal values at rest and the law of Nernst say the same, and only the quotient of two activities counts.
- P7 chapter 7: the current of Butler and Volmer grows with the overpotential and is zero only at rest. Each current has one overpotential, and the slope at rest does not contain the transfer coefficient.
- P7 chapter 8: no net current crosses a wall with a constant field at the voltage of Goldman, and at no other. With two plus ions this voltage lies between their two balance voltages.
- T1 chapter 3: the balances of any set of boxes add up to the balance of a line round all of them.
- T1 chapter 4: at most `n - r` reactions that keep all atoms are independent, and this number is reached.
- T1 chapter 5: what a plant with a recycle uses of its feed, from the steady stream and from the sum of all rounds. A substance that does not react comes to rest only with a purge.
- T1 chapter 8: the temperature of a gas that is pressed without heat follows a power of the pressure.
- T1 chapter 10: a box that starts empty comes to rest at flow times mean time, and it has more than 95 percent of this after three mean times.
- T1 chapter 10: a stirred tank with clean water washes out by one exponential, and by no other curve.
- T1 chapter 11: where the line through two guesses crosses the line of equal numbers, and why the jump is exact for a straight rule.

## [0.3.9] - 2026-12-24

### Added

- Three new libraries: `B1`, Biochemistry, `E2`, Environmental Chemistry, and `F7`, Symmetry and Group Theory in Chemistry.
- A1 chapter 11: with standard additions the line meets the axis at minus the amount in the sample, for each slope that is not zero, and two portions give this amount without the slope.
- A1 chapter 13: the total of any number of independent sources is never smaller than one of them and never larger than their plain sum. One more source that is at most a third of another one adds less than 6 percent.
- B1 chapter 6: the balance of coming and going at one seat gives the curve `p / (p + p50)`, with one half at `p50` and at no other pressure.
- E2 chapter 1: a store with a steady source goes to its new steady state by one exponential, and by no other curve.
- E2 chapter 2: the share of a substance in each box does not depend on the total amount, and the shares add up to 1.
- F7 chapter 4: the order of a subgroup divides the order of the group, by rows of equal length, and the size of a class times the number of the moves that change places is the order of the group.

### Changed

- `Chemistry3.Core.Ladder` now holds the mathematics of forms on a ladder of steps, taken from A1 chapter 4. The labels and the statements of A1 chapter 4 stay, and `share_next` no longer asks for a positive `h`.

## [0.3.8] - 2026-12-23

### Added

- Three new libraries: `P3`, Chemical Thermodynamics, `O1`, Organic Chemistry I, and `A1`, Quantitative Analysis.
- P3 chapter 1: no quantity of temperature and volume has the heat of an ideal gas as its change.
- P3 chapter 2: the work of a slow change at one temperature, and less work from one step against the end pressure. The temperature and the pressure of an ideal gas that gets no heat.
- P3 chapter 4: the statement of Clausius follows from that of Kelvin. No engine between two stores is better than one that runs both ways, so all of these have one efficiency.
- P3 chapter 6: two relations of Maxwell from the equality of the mixed slopes. The slope of `G / T` against `1 / T` is the enthalpy. The energy as a function of the entropy comes back from the lowest values of `U - T S`.
- P3 chapter 7: the Gibbs energy is the sum of amount times price for any number of substances, the prices do not depend on how much mixture there is, and the law of Gibbs and Duhem.
- P3 chapter 8: the critical point of van der Waals is the only place where the curve is level and does not bend, with its pressure and the number 3/8. Above it no curve has a loop. The rule of the two equal areas.
- P3 chapter 9: the slope of the border between two phases, the vapour pressure at two temperatures, and the phase rule as the dimension of a space of small steps. When the conditions are not independent, there are at least as many freedoms as the rule says.
- P3 chapter 10: from Raoult for A follows Henry for B, with the constant when the range reaches pure B. The test with two areas. The curve of mixing has a hump exactly when `Ω` is larger than `2 R T`.
- P3 chapter 12: the slope of the Gibbs energy along a reaction. For A ⇌ B in an ideal gas there is one lowest point, and its place is known. For any number of ideal gases, pure solids and reactions, a mixture where all slopes are zero lies lower than every other one that the reactions can make.
- O1 chapter 5: the shares of any number of conformers add up to 1, the ratio of two depends only on the difference of the energies, and the lower one has more.
- O1 chapter 6: a molecule, given as one set of points for each kind of atom, that some mirror movement brings onto itself is the same as each of its mirror images, up to a turn and a shift.
- O1 chapter 7: the ratio of two products from one start, as rates and as amounts, two passes in a row, and the place and the height of the pass between two equal parabolas.
- O1 chapter 8: when each act turns a molecule with the chance `p`, `x` acts for each molecule leave the part `exp (-2px)` of the rotation, by small steps and by chance.
- A1 chapter 4: the shares of the forms of an acid with any number of protons, the mean charge that grows with the pH, and one pH, and only one, that closes the balance of charge for any mixture of acids.

## [0.3.7] - 2026-12-23

### Added

- F3 chapter 10: when `j` readings change, and `j` is less than half of all, the median stays within `j` places of its old place in the row. When more than half go beyond a bound, the median goes with them. No reading of `N` is farther from the mean than `(N - 1) / √N` standard deviations, and one far reading among equal ones lies just there.
- F3 chapter 11: the scatter of the mean of one laboratory from its two parts, the scatter of the difference of two results, and the best weights for any number of values with the uncertainty of the common value.
- F4 chapter 5: the number of rings and extra bonds of a molecule from its formula.
- S13, a new library. Chapter 4: the mean mass lies between the lightest and the heaviest isotope, two isotopes have one mixture for each mean, and three always have another one. Chapter 7: the rooms of shell `n` fill a square. Chapter 12: from "an atom does not age" to the share `(1/2)^(t/T)` for every time.

## [0.3.6] - 2026-12-23

### Added

- F4 chapter 8: an alkane with `n` carbon atoms has `2n + 2` hydrogen atoms for every pattern of branches, and each ring takes two of them away.
- F4 chapter 10: two groups on a ring with `n` equal corners. Two drawings show the same molecule exactly when the groups are the same number of steps apart, and there are `n / 2` forms, without the rest of the division. For benzene these are three.

## [0.3.5] - 2026-12-23

### Added

- F1 chapter 6: the third slope of a surface from the other two, and the product of the three slopes in a ring. No quantity of temperature and pressure has the work of an ideal gas as its change, not even on a small rectangle. The two conditions for the best line hold exactly at the lowest point, and there is one such line when the points do not all stand at the same `x`.
- F1 chapter 11: the number of choices and the chances of a count, its mean and its spread, and the law for rare events as a limit. Bounds for the logarithm of a factorial. The number of ways to share packets of energy, the exact factor of one more packet, and its limit for a large store. The bell curve for coins, with bounds for the shape and the height in the middle.

## [0.3.4] - 2026-12-23

### Added

- F1 chapter 8: the four corners of the cube around methane, and that among `n` arrows some two have an angle whose cosine is at least `-1/(n-1)`. The arrows that stand upright on two others and the length of the vector product. The dihedral angle of a chain of four atoms with its sign. The distance and the volume in a box whose axes lean. A stiff molecule that moves without a jump keeps its triple product, so it never becomes its mirror image unless this number is zero.
- F1 chapter 12: the exponential lies between two sums of its series that follow each other, for every number of terms. The Morse curve against its parabola. The error of the short formula for a weak acid, the steps that put the answer back in, and the quadratic formula without a subtraction.

## [0.3.3] - 2026-12-23

### Added

- P2 chapter 4: the number of ways of a split. The even split alone has nearly the entropy of all arrangements together, and the difference is at most `kB ln(2n + 1)`. The temperature at which the sign of the Gibbs energy turns, and the two cases in which it never turns.
- P1 chapter 5: the lines of hydrogen and the choice of the zero give the levels `-C/n²` and no others, and the lines of a series crowd below a limit.
- P1 chapter 13: the mean speed of a gas is not above `√(3kT/m)`, and it is below when two molecules have different speeds.
- F1 chapter 9: when a table with two rows has a direction that stays, two pendulums on one string, the two stretches of three atoms on a line, the chain A to B to C as a sum of three parts, two levels that a coupling pushes apart, and the right angle between the directions of a symmetric matrix.

## [0.3.2] - 2026-12-23

### Added

- F1 chapter 7: the curves of the first and the second order and that there is no other, a steady supply with a loss, a reaction that also runs back, a stirred tank with a flow, and two steps in a row with the time when there is most of the middle substance, for two different constants and for two equal ones. The rate at which the last substance forms does not show which of the two constants comes first.

## [0.3.1] - 2026-12-23

### Added

- The library `F2`, Laboratory Practice and Safety.
- F1 chapter 2: the pH of an equal mixture lies above the smaller pH by less than `log 2`, and below the mean of the two.
- F1 chapter 3: all answers of the table of the propane flame and of the table of permanganate and peroxide, the two half-reactions whose electrons go out, the long equation with the number 1399, and the two conserved sums of an enzyme with any speeds of its two steps.
- F2 chapter 5: what a rinse leaves, and the same solvent in more rinses, with the floor `exp(-V/r)`.
- F2 chapter 8: what an extraction in equal portions leaves, and its floor `exp(-KV/W)`.
- F3 chapter 9: `r²` is the part of the total that the line explains, so it lies between 0 and 1, and the uncertainty of a value that is read back from the line.
- F4 chapter 6: an exchange of two of four groups is a mirror, and after `n` exchanges the determinant of the motion is `(-1)^n`.
- F4 chapter 7: curved arrows leave the sum of the formal charges as it was.

### Changed

- P2 chapter 6: seven statements move to a label that the text has. `orderLaw_unique` goes to `der:fas-first-order`, `firstOrder_half_life` and `firstOrder_half_lives` to `der:fas-half-life`, `secondOrder_half_life` and `secondOrder_iff_inv_line` to `der:fas-second-order`, `zeroOrder_half_life` to `der:fas-zero-order`, and `arrhenius_strictMonoOn` to `der:fas-arrhenius-line`. The labels `law:fas-half-life`, `cor:fas-half-lives`, `der:fas-one-course`, `der:fas-second-half-life`, `der:fas-second-order-line`, `der:fas-zero-half-life` and `cor:fas-warm-is-faster` are gone.
- P2 chapter 1: the two statements on the vitamin C clock, `clock_balanced_iff` and `clock_atoms_without_charge`, have no label now. They stay as examples.
- A pull request needs the CI of GitHub to be green. A run on server3 is no longer asked for.

## [0.3.0] - 2026-12-23

### Added

- The libraries `F1`, `F3` and `F4`: Mathematics for Chemists, Measurement and Statistics for Chemists, and The Language of Chemistry.
- F1 chapter 4: the relative rate as the slope of the logarithm, and the top of a parabola from three readings.
- F1 chapter 5: the area between the low sum and the high sum, the work of a gas at one temperature, the error of the trapezoids, the rule of Simpson, the area under a bell, and the mean life `1/k` of something that decays at a fixed rate.
- F3 chapter 3: the scatter of a sum and of a mean of independent readings, and the division by one less than the number of readings.
- F3 chapter 4: the typical error of a mean from the bias and the scatter, one standard deviation from many pairs, and the count of one-sided rows of 46 signs.
- F3 chapter 9: the line of least squares is the only best line, for any points whose `x` are not all equal, and the standard uncertainty of its slope and of its constant.
- F4 chapter 3: the numbers of ions of a neutral salt.
- The library `P1`, General Chemistry: The Structure of Matter.
- P1 chapter 1: whole atoms give a ratio of whole numbers, whatever their masses, and the mean square distance of a walker with a coin is the number of steps.
- P1 chapter 3: the largest run of a reaction that takes no amount below zero is the smallest quotient of amount and coefficient, for any number of reactants.
- P1 chapter 4: the mean mass lies between the lightest and the heaviest isotope, the mean mass of two isotopes fixes their shares, and the pattern of lines of a molecule with `n` atoms of an element with two isotopes.
- P1 chapter 6: the level `n` has `n²` orbitals, as a count of the pairs of quantum numbers.
- P1 chapter 7: the length of each row of the table, `2 (k/2 + 1)²` with `k/2` rounded down, from the rule of filling.
- P1 chapter 9: the sum for one ion in a row of ions goes to `2 ln 2`, and after `n` steps it is at most `2 / (n + 1)` away from it.
- P1 chapter 10: a drawing of dots and lines as a set of atoms and a set of shared pairs, the number of shared pairs when each atom has its full count, and the formal charges that add up to the charge of the whole.
- P1 chapter 11: four bonds with the same angle between each two of them have the cosine `-1/3`, whatever their lengths, and the corners of a cube show this angle.
- P1 chapter 12: two equal levels with a coupling part into two and there is no third one, and four electrons in them gain nothing, or lose when the waves overlap. Four equal levels with the same coupling between each two part into one and three.
- P1 chapter 14: two hydrogen bonds for each molecule of ice.
- The library `P2`, General Chemistry: Reactions and Energy, the first volume with Lean boxes.
- P2 chapter 1, second part: the extent of reaction keeps the atoms and the charge, the species that runs out first sets the largest extent, and the equation of the ethanol flame.
- P2 chapter 1: an equation is balanced when, and only when, its vector of whole numbers is in the kernel of the composition matrix (atoms and charge), a kernel of rank 1 gives one set of smallest whole numbers, and the equation of the slow step of the vitamin C clock.
- P2 chapter 3: the enthalpies of the free atoms drop out of the enthalpy of a balanced reaction.
- P2 chapter 5: `ΔG = ΔG° + RT ln Q` for any number of substances and the direction of a reaction, at most one end for each start, the end of the reaction of hydrogen and iodine, the split part of N₂O₄ and the part of ammonia with the pressure, and the constant at another temperature.
- P2 chapter 6: the rate law `d[A]/dt = -k [A]ⁿ` of one substance and the uniqueness of its solution, the first-order law `[A] = c₀ exp(-k t)` with its half-life `ln 2 / k`, the second-order law `[A] = c₀ / (1 + k c₀ t)` with its half-life `1 / (k [A])`, and the straight lines of `ln [A]` and of `1 / [A]` against the time.
- P2 chapter 6, second part: the zero-order law and its half-life, bounds for the time of the switch in the vitamin C clock, the part `exp(-Ea / (R T))` of the meetings with enough energy, the straight line of `ln k` against `1 / T`, the activation energy from two temperatures, two steps in a row with a slow first step, and a fast equilibrium before a slow step.
- P2 chapter 6: the docstrings say which substance each rate constant belongs to. The label `law:fas-half-life` is now on `firstOrder_half_life`, which has the rate law as its assumption.
- P2 chapter 7: the rate of an enzyme with one pocket, `r = rmax [S] / (KM + [S])`, from the balance of the free and the busy enzymes; the rate grows with the substrate, stays below `rmax`, and is one half of it exactly at `[S] = KM`.
- P2 chapter 7, second part: the rate on a surface with two guests, and the one best amount of the first guest.
- P2 chapter 8: the four facts of a weak acid are one cubic equation, this equation has one positive solution, and the relative error of the short formula `h = √(Ka c)` lies between two bounds.
- P2 chapter 9: the capacity of a buffer is the derivative of the strong base with respect to the pH, and the part of the buffer is largest at `h = Ka`.
- P2 chapter 10: the solubility of a salt with one ion there already, and the one pH of limestone water under carbon dioxide.
- P2 chapter 11: the voltage of a cell is zero when, and only when, the mixture is at equilibrium.
- P2 chapter 13: the total carbon and the alkalinity fix the pH of a sea water, and more carbon dioxide at the same alkalinity means less carbonate.

## [0.1.0] - 2026-12-22

### Changed

- CI downloads the elan installer to the temporary folder of the runner, at a fixed commit. The checkout stays clean, so `build/book.json` of a CI run has `dirty` false, and CI checks this.

## [0.0.1] - 2026-12-22

### Added

- The package `Chemistry3` on Lean, Mathlib and Physlib v4.36.0, with the library `Chemistry3Core` and the attribute `book`, which ties a declaration to a label of the handbook.
- `lake exe bookexport`, which writes `book.json`, and the checks `checkimports` and `checkaxioms`, each with files that it must reject.
- `volumes.json`, the 248 volumes of the roadmap with their shelves, levels and prerequisites.
- The layout, the checks and the programs come from physics3-lean, which has the same author and licence.
